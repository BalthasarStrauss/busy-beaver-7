(* CTL7D_5033.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5033) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5033_00 : ~halts (TM_from_str "1RB0RF_1LC1LF_---0LD_1LE1LG_0RF0LB_1LD1RA_0RG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RF_---0RD_1RE1RG_0LF0RB_1RD1LA_0LG1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5033_01 : ~halts (TM_from_str "1RB0RF_1LC1LF_---0LD_1LE1LG_0RF0LB_1LD1RA_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RF_---0RD_1RE1RG_0LF0RB_1RD1LA_1RD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5033_02 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LA0LD_0RE0LD_1LB1RG_0RD1RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RA0RD_0LE0RD_1RB1LG_0LD1LA_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5033_03 : ~halts (TM_from_str "1RB0RF_1LC1RC_1LD0LD_1LE1LC_1LF0RG_1RG1RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LC_1RD0RD_1RE1RC_1RF0LG_1LG1LA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5033_04 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LE1LA_1RA0RB_1RD1LF_1LE0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LD_0RE1RA_1LA0LB_1LD1RF_1RE0LG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5033_05 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RB0LD_1LA1LG_1RA---_1RC0LF_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1LB0RD_1RA1RG_1LA---_1LC0RF_1LG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5033_06 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0LE_1RA0LE_1LC1LD_1RG0RD_0LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD0RE_1LA0RE_1RC1RD_1LG0LD_0RG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5033_07 : ~halts (TM_from_str "1RB0RF_1RC0LA_1LD0RB_---0LE_1LF0RE_0LG0LC_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RA_1RD0LB_---0RE_1RF0LE_0RG0RC_1LA0RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5033_08 : ~halts (TM_from_str "1RB0RF_1RC0LC_1LD1RA_1LE0LD_1LB1LG_0RE---_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RC_1RD1LA_1RE0RD_1RB1RG_0LE---_1RB0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5033_09 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD1RB_1LC0RG_0RF1LE_0RA0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_1LD1LB_1RC0LG_0LF1RE_0LA0RD_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5033_10 : ~halts (TM_from_str "1RB0RF_1RC0LF_1RD0RC_1LE1RB_1LB0LE_1LG0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RF_1LD0LC_1RE1LB_1RB0RE_1RG0RA_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5033_11 : ~halts (TM_from_str "1RB0RF_1RC0RE_1LD0LB_1LE0LD_0LF1LE_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_1RD0RB_1RE0RD_0RF1RE_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5033_12 : ~halts (TM_from_str "1RB0RF_1RC0RE_1LD0RG_1RE1LD_1RF0LE_1RA1LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_1RD0LG_1LE1RD_1LF0RE_1LA1RA_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5033_13 : ~halts (TM_from_str "1RB0RF_1RC1LE_0RD1RA_1RE1RD_1LB0LB_0RB1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RE_0LD1LA_1LE1LD_1RB0RB_0LB1LG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5033_14 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD0RB_1LD0LE_1LA0LF_0RG0LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1LD0LB_1RD0RE_1RA0RF_0LG0RE_0RC---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5033_15 : ~halts (TM_from_str "1RB0RG_0LC0RC_1LD1RC_1RA0RE_1LF1RE_0LD0LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LC_1RD1LC_1LA0LE_1RF1LE_0RD0RF_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5033_16 : ~halts (TM_from_str "1RB0RG_0LC1LD_1LG0RD_1LE0RA_1LF---_1LB0LA_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RD_1RG0LD_1RE0LA_1RF---_1RB0RA_1LD0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5033_17 : ~halts (TM_from_str "1RB0RG_0LC1RC_0RA1RD_1LE1LF_0RB1LB_1RF0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LC_0LA1LD_1RE1RF_0LB1RB_1LF0RD_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5033_18 : ~halts (TM_from_str "1RB0RG_0RC---_1LC0LD_1LE1RC_1RF1LD_1RA1LF_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RC0RD_1RE1LC_1LF1RD_1LA1RF_0RA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5033_19 : ~halts (TM_from_str "1RB0RG_0RC0LD_1RD0LA_1LE1RF_1LB0LE_0RA---_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RD_1LD0RA_1RE1LF_1RB0RE_0LA---_0RC1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5033_20 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD1RA_1LB1LF_1LB0LD_1LD1RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1LD1LA_1RB1RF_1RB0RD_1RD1LE_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5033_21 : ~halts (TM_from_str "1RB0RG_0RC0LF_0RD1RA_1RE0LE_1LB1RE_1LD0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_0LD1LA_1LE0RE_1RB1LE_1RD0RA_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5033_22 : ~halts (TM_from_str "1RB0RG_0RC0RF_0LD0LE_1RE0RA_1LF---_1RD1LC_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_0RD0RE_1LE0LA_1RF---_1LD1RC_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5033_23 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD---_0LE0LF_1RA1LF_1LE0RD_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD---_0RE0RF_1LA1RF_1RE0LD_0RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5033_24 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD0RC_0LD0LE_1RA1RC_1LE1RF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD0LC_0RD0RE_1LA1LC_1RE1LF_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
