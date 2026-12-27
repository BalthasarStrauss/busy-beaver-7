(* CTL7D_5667.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5667) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5667_00 : ~halts (TM_from_str "1RB0RD_1LC1RB_0LC1RA_0RB0RE_0RF---_1LG1RF_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LB_0RC1LA_0LB0LE_0LF---_1RG1LF_0RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5667_01 : ~halts (TM_from_str "1RB0RD_1LC1RB_0RE1LD_1RB0LC_0RF---_1RG0LF_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LB_0LE1RD_1LB0RC_0LF---_1LG0RF_1LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5667_02 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LA---_1RE0RE_1LF1RD_1LG0RB_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RF_1RA---_1LE0LE_1RF1LD_1RG0LB_0RA0RG") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5667_03 : ~halts (TM_from_str "1RB0RD_1RC1LE_0RD1RF_1LA0LA_---0LF_0RB0RG_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RE_0LD1LF_1RA0RA_---0RF_0LB0LG_0RG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5667_04 : ~halts (TM_from_str "1RB0RE_0LC0RA_0RA1LD_1LB0LF_1LF1RE_1LG1LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LA_0LA1RD_1RB0RF_1RF1LE_1RG1RC_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5667_05 : ~halts (TM_from_str "1RB0RE_0RC---_1RD1RG_1LE1RA_0LF0LE_0RB0LC_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1LD1LG_1RE1LA_0RF0RE_0LB0RC_0LC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5667_06 : ~halts (TM_from_str "1RB0RE_0RC0LG_1RD1RB_1LE1RA_0LF0LE_0RB0LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RG_1LD1LB_1RE1LA_0RF0RE_0LB0RC_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5667_07 : ~halts (TM_from_str "1RB0RE_0RC0RB_0RD0RA_1LE0LF_0LF---_1RC0LG_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LB_0LD0LA_1RE0RF_0RF---_1LC0RG_1RF0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5667_08 : ~halts (TM_from_str "1RB0RE_0RC1LD_1RD0RB_0LB0LE_1LG0LF_1RG1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RD_1LD0LB_0RB0RE_1RG0RF_1LG1RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5667_09 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD1RC_0LA1LG_0RB---_0LE1LD_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RF_1RD1LC_0RA1RG_0LB---_0RE1RD_0RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5667_10 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD1LC_0RA0LG_0RF1RA_0LB---_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD1RC_0LA0RG_0LF1LA_0RB---_0RC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5667_11 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LE0LD_1LB0LF_1RA0RE_1RB0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RE0RD_1RB0RF_1LA0LE_1LB0RG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5667_12 : ~halts (TM_from_str "1RB0RE_1LC1LE_1RA1LD_0RA0LF_0LB1RA_0LA1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RE_1LA1RD_0LA0RF_0RB1LA_0RA1RG_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5667_13 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LF0LD_0LE0RC_0RB0LC_1LE0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RF0RD_0RE0LC_0LB0RC_1RE0RG_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5667_14 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LF0LD_0LE1LE_0RB0LC_1LE0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RF0RD_0RE1RE_0LB0RC_1RE0RG_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5667_15 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LE0LD_1LB1LG_1LA0RF_---0RE_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RE0RD_1RB1RG_1RA0LF_---0LE_1RC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5667_16 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA1LD_1RC0LD_1RD1RE_---0LG_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1LA1RD_1LC0RD_1LD1LE_---0RG_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5667_17 : ~halts (TM_from_str "1RB0RE_1RC0RC_1LD0RG_1LA0LD_0RF1RF_0LC1RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LC_1RD0LG_1RA0RD_0LF1LF_0RC1LE_1RC---") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5667_18 : ~halts (TM_from_str "1RB0RE_1RC1LF_0LD1LD_1RA1LC_1RF0RD_0RA0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RF_0RD1RD_1LA1RC_1LF0LD_0LA0RG_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5667_19 : ~halts (TM_from_str "1RB0RE_1RC1RA_0LD0LG_1RB1LD_0RB1LF_0LC0LE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LA_0RD0RG_1LB1RD_0LB1RF_0RC0RE_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5667_20 : ~halts (TM_from_str "1RB0RF_0LC1LA_---1LD_1LE0LD_1RB0RG_1LC1RG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RA_---1RD_1RE0RD_1LB0LG_1RC1LG_1LA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5667_21 : ~halts (TM_from_str "1RB0RF_0RC0LG_1LD1RE_0RE0LF_1LG1RC_1LF0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RG_1RD1LE_0LE0RF_1RG1LC_1RF0RA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5667_22 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD---_0LD1RA_1LE0RA_0RG0LF_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD---_0RD1LA_1RE0LA_0LG0RF_1RF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5667_23 : ~halts (TM_from_str "1RB0RF_0RC0RG_1RD0RB_1LE---_0LE1RA_1LF0LE_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LG_1LD0LB_1RE---_0RE1LA_1RF0RE_1RG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5667_24 : ~halts (TM_from_str "1RB0RF_1LB1LC_0LD0RB_0RE1LD_1RA1RF_1RG0RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_0RD0LB_0LE1RD_1LA1LF_1LG0LB_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
