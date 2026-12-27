(* CTL7D_4591.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4591) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4591_00 : ~halts (TM_from_str "1RB0RE_1RC---_0RD1LA_1LE0RF_0LF0LC_1LG0RD_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_0LD1RA_1RE0LF_0RF0RC_1RG0LD_1LD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4591_01 : ~halts (TM_from_str "1RB0RE_1RC1RG_1LD0RD_0RF1LE_1LA0LD_1LD1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LG_1RD0LD_0LF1RE_1RA0RD_1RD1LF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4591_02 : ~halts (TM_from_str "1RB0RE_1RC1RG_1RD0RF_1LA0LF_1LF1RE_0RE1LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LG_1LD0LF_1RA0RF_1RF1LE_0LE1RD_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4591_03 : ~halts (TM_from_str "1RB0RF_0LC1RA_1LB1LD_1LE0LA_1RA1LB_1RD1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LA_1RB1RD_1RE0RA_1LA1RB_1LD1LG_1LB---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4591_04 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LE1LD_0RE1LB_1RA0LD_0RD1RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1RE1RD_0LE1RB_1LA0RD_0LD1LE_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4591_05 : ~halts (TM_from_str "1RB0RG_0LC1RF_1LE1RD_1LC0RD_0LC0LF_1RA1RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LF_1RE1LD_1RC0LD_0RC0RF_1LA1LB_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4591_06 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LB0LD_1RD1RE_1RB0RA_1LB0RF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_0RB0RD_1LD1LE_1LB0LA_1RB0LF_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4591_07 : ~halts (TM_from_str "1RB1LA_1LC1RB_0LA1LD_1RE0LG_0RB1RF_---1RD_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LB_0RA1RD_1LE0RG_0LB1LF_---1LD_0LE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4591_08 : ~halts (TM_from_str "1RB1LA_1RC0LE_0RD0RC_1LE1RD_0LF0LA_0LA1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_0LD0LC_1RE1LD_0RF0RA_0RA1RG_---0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4591_09 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LG1LD_1RB1LC_1RA0LF_0RB1LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_0RG1RD_1LB1RC_1LA0RF_0LB1RF_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4591_10 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LE_1RE1RD_1LA0LF_1RG1LF_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1LD0RE_1LE1LD_1RA0RF_1LG1RF_1RA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4591_11 : ~halts (TM_from_str "1RB1LD_0RC0RD_1LA---_1RE0LG_1RF1LE_0LD0RB_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LD_1RA---_1LE0RG_1LF1RE_0RD0LB_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4591_12 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LC0RA_0LA0LF_0RC0LD_1LA1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RC0LA_0RA0RF_0LC0RD_1RA1RG_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4591_13 : ~halts (TM_from_str "1RB1LE_0LC0RE_---1RD_1LA1LD_1RF0LD_1RG1LF_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LE_---1LD_1RA1RD_1LF0RD_1LG1RF_0RE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4591_14 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RA_0RE0LF_0RC1RC_0LD1LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LA_0LE0RF_0LC1LC_0RD1RG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4591_15 : ~halts (TM_from_str "1RB1LE_1LC0LB_1RE1LD_1RA---_0RE0RF_1LG0LC_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RB_1LE1RD_1LA---_0LE0LF_1RG0RC_0RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4591_16 : ~halts (TM_from_str "1RB1LE_1LC1RF_1RE1RD_0LE0RC_1LA0LA_1RG1RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LF_1LE1LD_0RE0LC_1RA0RA_1LG1LB_1LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4591_17 : ~halts (TM_from_str "1RB1LE_1RC0RD_0LD1RA_0LE1LD_0RB0LF_0LG1LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_0RD1LA_0RE1RD_0LB0RF_0RG1RA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4591_18 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RC_1LG1LA_1RB---_0RB0RD_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD0LC_1RG1RA_1LB---_0LB0LD_0RD0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4591_19 : ~halts (TM_from_str "1RB1LF_0RC1LD_1LB1RC_1LE0LB_1RA0RD_1RG1RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RD_1RB1LC_1RE0RB_1LA0LD_1LG1LF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4591_20 : ~halts (TM_from_str "1RB1LF_0RC1RF_1LD0RA_1LE0LG_1LB0LC_1RE0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LF_1RD0LA_1RE0RG_1RB0RC_1LE0RE_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4591_21 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LG0LD_0RE0RA_1LA1RE_1LB0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1RG0RD_0LE0LA_1RA1LE_1RB0RA_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4591_22 : ~halts (TM_from_str "1RB1LF_1LC1RD_0RB0LC_1RA1RE_1LA1LG_---0LD_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_0LB0RC_1LA1LE_1RA1RG_---0RD_0RB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4591_23 : ~halts (TM_from_str "1RB1RA_1LC0RB_1LB1LD_0RA1LE_0LG0LF_0RF0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_1RB1RD_0LA1RE_0RG0RF_0LF0RD_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4591_24 : ~halts (TM_from_str "1RB1RA_1LC0RB_1RA0LD_1RE0LG_0RE0RF_0RB---_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_1LA0RD_1LE0RG_0LE0LF_0LB---_0LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
