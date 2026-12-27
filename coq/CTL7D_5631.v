(* CTL7D_5631.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5631) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5631_00 : ~halts (TM_from_str "1RB0RB_0RC1RG_1RD0RD_1LE1LB_0LD1LF_0LF1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LG_1LD0LD_1RE1RB_0RD1RF_0RF1LA_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5631_01 : ~halts (TM_from_str "1RB0RB_1LC0LF_1RF1LD_0RE1LE_0RG0LC_1RE1RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RF_1LF1RD_0LE1RE_0LG0RC_1LE1LA_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5631_02 : ~halts (TM_from_str "1RB0RB_1LC0RA_0LA1LD_0LE0LF_1LA0RG_0LC0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LA_0RA1RD_0RE0RF_1RA0LG_0RC0RG_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5631_03 : ~halts (TM_from_str "1RB0RB_1LC0RA_0LC0LD_0LE1RA_0LF1RE_1RF1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LA_0RC0RD_0RE1LA_0RF1LE_1LF1LG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5631_04 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LE0LD_1RA1LD_1LF0LG_0RA0LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LC_1RE0RD_1LA1RD_1RF0RG_0LA0RA_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5631_05 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LE0LD_1RA1LD_1LF0LG_0RB0LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LC_1RE0RD_1LA1RD_1RF0RG_0LB0RA_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5631_06 : ~halts (TM_from_str "1RB0RB_1LC0RF_1LE0LD_0LC0LG_1RB0RE_1RA0LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_1RE0RD_0RC0RG_1LB0LE_1LA0RC_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5631_07 : ~halts (TM_from_str "1RB0RB_1LC1LF_1LC0LD_0LE---_0LF0RA_0RF1LG_1RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RF_1RC0RD_0RE---_0RF0LA_0LF1RG_1LE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5631_08 : ~halts (TM_from_str "1RB0RB_1LC1RB_0RE1LD_1LB0LC_1RE1RF_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_0LE1RD_1RB0RC_1LE1LF_1LG1RF_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5631_09 : ~halts (TM_from_str "1RB0RB_1LC1RE_0RB1LD_1LE1LF_1RA1RB_0LG0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0LB1RD_1RE1RF_1LA1LB_0RG0RC_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5631_10 : ~halts (TM_from_str "1RB0RB_1RC1RA_1LD0LE_0RA0LD_0LG1LF_1RB1LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LA_1RD0RE_0LA0RD_0RG1RF_1LB1RC_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5631_11 : ~halts (TM_from_str "1RB0RB_1RC1RB_1LD1LE_0RC1LC_1RA0LF_0LG0LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LB_1RD1RE_0LC1RC_1LA0RF_0RG0RC_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5631_12 : ~halts (TM_from_str "1RB0RB_1RC1RB_1LD1RC_0LG0LE_0LD0RF_1RA---_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LB_1RD1LC_0RG0RE_0RD0LF_1LA---_1LF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5631_13 : ~halts (TM_from_str "1RB0RC_0LA1RE_1RD1LD_1LA1RG_1RC0LF_0RD1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1LE_1LD1RD_1RA1LG_1LC0RF_0LD1RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5631_14 : ~halts (TM_from_str "1RB0RC_0LC1RG_0RE0LD_1LC1LF_---1RA_1RE1LA_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LG_0LE0RD_1RC1RF_---1LA_1LE1RA_1RD0LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5631_15 : ~halts (TM_from_str "1RB0RC_0RC---_0RD0LG_1LE1RD_1LC1LF_0LA0LE_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_0LD0RG_1RE1LD_1RC1RF_0RA0RE_0LC1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5631_16 : ~halts (TM_from_str "1RB0RC_0RC0LF_0RD0RE_1LB---_1RD0RG_0LF1RA_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RF_0LD0LE_1RB---_1LD0LG_0RF1LA_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5631_17 : ~halts (TM_from_str "1RB0RC_0RC1RA_1LD0LF_1LE---_0RB1LC_1LG0RA_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LA_1RD0RF_1RE---_0LB1RC_1RG0LA_1RC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5631_18 : ~halts (TM_from_str "1RB0RC_0RC1RE_0RD---_0RE0RG_1LF0LA_0LF1RD_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LE_0LD---_0LE0LG_1RF0RA_0RF1LD_1RG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5631_19 : ~halts (TM_from_str "1RB0RC_1LB0LC_1RD1RE_1LA---_1LF1RC_0RA0LG_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB0RC_1LD1LE_1RA---_1RF1LC_0LA0RG_0RF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5631_20 : ~halts (TM_from_str "1RB0RC_1LC---_1RG0RD_1RA0LE_0RF1LE_1LB1RD_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1LG0LD_1LA0RE_0LF1RE_1RB1LD_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5631_21 : ~halts (TM_from_str "1RB0RC_1LC1RC_1LG0LD_1LE0LA_1LF---_0LC0LE_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LC_1RG0RD_1RE0RA_1RF---_0RC0RE_1LB0LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5631_22 : ~halts (TM_from_str "1RB0RC_1RC0LA_1RD0LE_1LE1RF_1LC1LA_1RB0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RA_1LD0RE_1RE1LF_1RC1RA_1LB0LG_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5631_23 : ~halts (TM_from_str "1RB0RD_0LC0LA_0LD0LC_0RE1LB_0RF1RE_1RG---_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RA_0RD0RC_0LE1RB_0LF1LE_1LG---_1RA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5631_24 : ~halts (TM_from_str "1RB0RD_0RC---_1RD1RC_1LE1RA_0LG1LF_1RC0LA_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_1LD1LC_1RE1LA_0RG1RF_1LC0RA_0LC0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
