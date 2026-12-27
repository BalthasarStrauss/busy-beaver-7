(* CTL7D_5599.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5599) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5599_00 : ~halts (TM_from_str "1RB0RF_0LC---_1RA1LD_1LE0LG_1RA1RC_1RE0LD_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1LA1RD_1RE0RG_1LA1LC_1LE0RD_0LC1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5599_01 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LD1RC_0RA1LE_1RF1LB_1RA0LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LG_1RD1LC_0LA1RE_1LF1RB_1LA0RE_---1LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5599_02 : ~halts (TM_from_str "1RB0RF_0LC1LA_---1LD_1LE0LD_0RF0RG_1LC1RG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RA_---1RD_1RE0RD_0LF0LG_1RC1LG_1LA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5599_03 : ~halts (TM_from_str "1RB0RF_0LC1RC_1RF0LD_1LE1LB_0RA0LD_0RG---_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LC_1LF0RD_1RE1RB_0LA0RD_0LG---_1RB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5599_04 : ~halts (TM_from_str "1RB0RF_0LC1RF_1LE1LD_0LE0RA_0RA0LG_1RD0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LF_1RE1RD_0RE0LA_0LA0RG_1LD0LA_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5599_05 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD1LA_0LD1RA_1LE1RC_---0RG_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD1RA_0RD1LA_1RE1LC_---0LG_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5599_06 : ~halts (TM_from_str "1RB0RF_0RC1LE_1RD---_1LE1RG_0LE0RA_1LF0LB_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RE_1LD---_1RE1LG_0RE0LA_1RF0RB_0LD0LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5599_07 : ~halts (TM_from_str "1RB0RF_1LC0LD_0RA0LD_0LE1RC_0LF1LG_1RD---_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_0LA0RD_0RE1LC_0RF1RG_1LD---_0RB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5599_08 : ~halts (TM_from_str "1RB0RF_1LC1LF_0LD0LC_0RE0RG_0RA---_1RA1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RF_0RD0RC_0LE0LG_0LA---_1LA1RG_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5599_09 : ~halts (TM_from_str "1RB0RF_1LC1LF_0LD0LC_0RE1LE_0RA1LC_1RA1LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RF_0RD0RC_0LE1RE_0LA1RC_1LA1RG_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5599_10 : ~halts (TM_from_str "1RB0RF_1LC1LG_1LE1LD_1LB0LD_0RA---_0RD1RF_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_1RE1RD_1RB0RD_0LA---_0LD1LF_0LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5599_11 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LG0LD_1LA1LE_0RA0LC_1LA0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RG0RD_1RA1RE_0LA0RC_1RA0LA_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5599_12 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LG0LD_1RA1LE_1LF0LC_1LA0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RG0RD_1LA1RE_1RF0RC_1RA0LA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5599_13 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LE0LD_0LC0LB_0RA0LG_1LA0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1RE0RD_0RC0RB_0LA0RG_1RA0LE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5599_14 : ~halts (TM_from_str "1RB0RF_1LC1RF_0LA1LD_0LE0LB_1RA1LG_1LB0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_0RA1RD_0RE0RB_1LA1RG_1RB0LE_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5599_15 : ~halts (TM_from_str "1RB0RF_1LC1RF_0RG0LD_1LE1LD_0RB0LC_1RA0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_0LG0RD_1RE1RD_0LB0RC_1LA0RA_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5599_16 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD1RG_1LE0LE_0RA0LD_1RF0LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1LD1LG_1RE0RE_0LA0RD_1LF0RB_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5599_17 : ~halts (TM_from_str "1RB0RG_0LC1RA_1RA0LD_0RE1LF_0RB1RE_1LD0LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LA_1LA0RD_0LE1RF_0LB1LE_1RD0RD_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5599_18 : ~halts (TM_from_str "1RB0RG_0LC1RF_1LD1LC_0RE1LF_---0RD_1RG0LC_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LF_1RD1RC_0LE1RF_---0LD_1LG0RC_0LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5599_19 : ~halts (TM_from_str "1RB0RG_0RC---_0RD0RA_1LE0RD_0LE1LF_1LG1RC_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_0LD0LA_1RE0LD_0RE1RF_1RG1LC_1LE0LE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5599_20 : ~halts (TM_from_str "1RB0RG_0RC---_0RD1LA_1LE1RG_1LF1RC_0LA0LF_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_0LD1RA_1RE1LG_1RF1LC_0RA0RF_1LD0RE") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5599_21 : ~halts (TM_from_str "1RB0RG_0RC0LC_1RD1RA_1LE1RC_0RA0LF_1LE0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RC_1LD1LA_1RE1LC_0LA0RF_1RE0RE_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5599_22 : ~halts (TM_from_str "1RB0RG_0RC0RB_0RD0RA_1LE0LF_0LF---_1RC0LG_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LB_0LD0LA_1RE0RF_0RF---_1LC0RG_1RF1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5599_23 : ~halts (TM_from_str "1RB0RG_0RC1LC_0LD1RG_0LE0RB_1LF1LD_0RA1LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RC_0RD1LG_0RE0LB_1RF1RD_0LA1RD_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5599_24 : ~halts (TM_from_str "1RB0RG_0RC1RA_1RD0LF_1RE0LC_1LF1LC_0RA0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_1LD0RF_1LE0RC_1RF1RC_0LA0RE_0RF---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
