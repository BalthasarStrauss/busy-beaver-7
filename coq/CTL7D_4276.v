(* CTL7D_4276.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4276) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4276_00 : ~halts (TM_from_str "1RB0LG_1LC0LE_0LD1LC_1LA0LB_1RA0RF_1RE1RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RE_0RD1RC_1RA0RB_1LA0LF_1LE1LA_---1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4276_01 : ~halts (TM_from_str "1RB0LG_1LC0LE_0LF1LD_1LE1LC_1RE0RF_1RA0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RE_0RF1RD_1RE1RC_1LE0LF_1LA0RA_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4276_02 : ~halts (TM_from_str "1RB0LG_1LC0LF_1LA0LD_0RE0RF_1LB---_1RD1RA_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_1RA0RD_0LE0LF_1RB---_1LD1LA_1RA1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4276_03 : ~halts (TM_from_str "1RB0LG_1LC0LF_1LD0LC_1RE0LB_0RF0RD_0LA0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_1RD0RC_1LE0RB_0LF0LD_0RA0LA_0LF---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4276_04 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RE0LD_1LB1LA_---1RF_1LD1RC_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_0LE0RD_1RB1RA_---1LF_1RD1LC_1LB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4276_05 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RE0LD_0LB0LA_1LB1RE_1LD1RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0LE0RD_0RB0RA_1RB1LE_1RD1LA_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4276_06 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RE0LD_1LE0LE_1LA0LE_1RB0RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0LE0RD_1RE0RE_1RA0RE_1LB0LC_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4276_07 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RE1RD_1RB0RC_1LF0LF_0LA1LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1LE1LD_1LB0LC_1RF0RF_0RA1RE_0RD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4276_08 : ~halts (TM_from_str "1RB0LG_1LC1RC_---1RD_1RF1LE_0RC1LA_1LC0RD_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LC_---1LD_1LF1RE_0LC1RA_1RC0LD_0RE1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4276_09 : ~halts (TM_from_str "1RB0LG_1RC---_1RD1RA_0LE0RC_0LF1LE_0RC0RG_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1LD1LA_0RE0LC_0RF1RE_0LC0LG_0LG0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4276_10 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RB_0LD0LE_1LF1LA_---0LD_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0LB_0RD0RE_1RF1RA_---0RD_1RA1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4276_11 : ~halts (TM_from_str "1RB0RA_0LB1LC_1LD0LA_1RE0LC_1RF0RD_1LA0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RB1RC_1RD0RA_1LE0RC_1LF0LD_1RA0LG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4276_12 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RG1LD_0LE1LF_1RF---_1LF1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LG1RD_0RE1RF_1LF---_1RF1RB_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4276_13 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RG1LD_0LE1LF_1RF---_1RG1LB_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LG1RD_0RE1RF_1LF---_1LG1RB_1LA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4276_14 : ~halts (TM_from_str "1RB0RA_0LC0RC_1RE1LD_0LB1LC_1RF0RD_1LG---_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LC_1LE1RD_0RB1RC_1LF0LD_1RG---_1RA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4276_15 : ~halts (TM_from_str "1RB0RA_0RC0RF_1RD0LF_1RE1RA_0LF0RG_1LC0LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LF_1LD0RF_1LE1LA_0RF0LG_1RC0RE_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4276_16 : ~halts (TM_from_str "1RB0RA_0RC1RF_1LD---_1LE0LE_1RB0LD_0LA0RG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LF_1RD---_1RE0RE_1LB0RD_0RA0LG_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4276_17 : ~halts (TM_from_str "1RB0RA_1RC0RG_1RD0LE_1RE1RA_1LC0LF_0LE0RC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LG_1LD0RE_1LE1LA_1RC0RF_0RE0LC_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4276_18 : ~halts (TM_from_str "1RB0RB_0LC1RE_0LD1LC_1RE0LE_1RF0LG_1LC1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LE_0RD1RC_1LE0RE_1LF0RG_1RC1RA_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4276_19 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD1LG_0RE1LB_1RF---_1LG0LG_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LA_1LD1RG_0LE1RB_1LF---_1RG0RG_1RC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4276_20 : ~halts (TM_from_str "1RB0RB_1LC1LD_0LA1RB_1LC1RE_0RD1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RD_0RA1LB_1RC1LE_0LD1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4276_21 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RD0LB_1RF1RE_0RF---_1RA0RD_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_1LD0RB_1LF1LE_0LF---_1LA0LD_0RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4276_22 : ~halts (TM_from_str "1RB0RB_1RC0LC_1LD1RG_1RE0LD_1LF0RC_0LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RC_1RD1LG_1LE0RD_1RF0LC_0RC0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4276_23 : ~halts (TM_from_str "1RB0RB_1RC0RE_0LD0RF_0LE1LD_1RA0LE_1RG0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LE_0RD0LF_0RE1RD_1LA0RE_1LG0RD_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4276_24 : ~halts (TM_from_str "1RB0RB_1RC0RE_1LD1RG_1RF0LE_1LD0LE_0RA0RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LE_1RD1LG_1LF0RE_1RD0RE_0LA0LD_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
