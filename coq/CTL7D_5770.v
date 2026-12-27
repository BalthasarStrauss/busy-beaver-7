(* CTL7D_5770.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5770) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5770_00 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LD0RC_1RE0LF_0RB1RE_---0LG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1RD0LC_1LE0RF_0LB1LE_---0RG_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5770_01 : ~halts (TM_from_str "1RB0LB_1RC1LD_1LD0RE_0LA1LE_1LG1RF_---0RG_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RD_1RD0LE_0RA1RE_1RG1LF_---0LG_1RC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5770_02 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD1LG_1LA0LF_---0RA_0RC0RG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1LE_1RD1RG_1RA0RF_---0LA_0LC0LG_1LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5770_03 : ~halts (TM_from_str "1RB0LC_0LC0RD_---1LA_0RE1RD_1LF1LG_1RE0RD_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LD_---1RA_0LE1LD_1RF1RG_1LE0LD_1LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5770_04 : ~halts (TM_from_str "1RB0LC_0LC1RA_0LG1LD_0LE1LF_0RA---_0LG1LA_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LA_0RG1RD_0RE1RF_0LA---_0RG1RA_1LE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5770_05 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RA_1LE0LF_0LG1RF_1LA1LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0LA_1RE0RF_0RG1LF_1RA1RD_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5770_06 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD0LF_1RD0LE_0LF1LF_0RB0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD0RF_1LD0RE_0RF1RF_0LB0RG_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5770_07 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1LF_1RE1RE_1LC1RE_0LG1LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD1RF_1LE1LE_1RC1LE_0RG1RA_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5770_08 : ~halts (TM_from_str "1RB0LC_0RC1RA_0RD1LG_1LE1RD_0LF1LA_1RC0RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LA_0LD1RG_1RE1LD_0RF1RA_1LC0LC_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5770_09 : ~halts (TM_from_str "1RB0LC_0RC1RA_1RD1LC_1LE0LG_1RF0LD_1LB1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LA_1LD1RC_1RE0RG_1LF0RD_1RB1LE_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5770_10 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RD0LC_0RE1RA_0LG1RF_0RG---_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1LD0RC_0LE1LA_0RG1LF_0LG---_1RA0LD") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5770_11 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1LE_1LA1LF_0RA0RG_---1LB_0LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD1RE_1RA1RF_0LA0LG_---1RB_0RG0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5770_12 : ~halts (TM_from_str "1RB0LC_1LA1RF_0LD0LG_0RE0LA_0RA0RA_1RA0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_0RD0RG_0LE0RA_0LA0LA_1LA0LA_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5770_13 : ~halts (TM_from_str "1RB0LC_1LA1RF_0RD1LG_1LE1LF_1RF---_1RB0RB_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_0LD1RG_1RE1RF_1LF---_1LB0LB_1RD0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5770_14 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD1LG_1LE---_1LF0RE_1RB0RE_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD1RG_1RE---_1RF0LE_1LB0LE_1RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5770_15 : ~halts (TM_from_str "1RB0LC_1LB1RA_0RA1LD_0LE1LG_0LF---_1RC0RC_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1LA_0LA1RD_0RE1RG_0RF---_1LC0LC_0LF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5770_16 : ~halts (TM_from_str "1RB0LC_1LC0RD_0LE0LD_0RB1LA_1RF1LG_1LD---_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_0RE0RD_0LB1RA_1LF1RG_1RD---_0LF0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5770_17 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RB1LD_1LE0LG_1LB0LD_1RA0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1LB1RD_1RE0RG_1RB0RD_1LA0LB_0RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5770_18 : ~halts (TM_from_str "1RB0LC_1LC0RG_1RE0LD_0RE1LG_0RF---_1RA0LF_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_1LE0RD_0LE1RG_0LF---_1LA0RF_1RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5770_19 : ~halts (TM_from_str "1RB0LC_1LC1RA_0RA1LD_0LE1LF_0RA---_0LG1LA_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LA_0LA1RD_0RE1RF_0LA---_0RG1RA_1LE0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5770_20 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LD1LA_1LE0LG_1RF1RE_0RB0RF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1RD1RA_1RE0RG_1LF1LE_0LB0LF_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5770_21 : ~halts (TM_from_str "1RB0LC_1LC1RE_0RA0LD_1LB1LF_0RA1RB_---0LG_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0LA0RD_1RB1RF_0LA1LB_---0RG_1RE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5770_22 : ~halts (TM_from_str "1RB0LC_1LC1RF_0RG0LD_1LE1LA_0RB---_1RB1RE_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_0LG0RD_1RE1RA_0LB---_1LB1LE_0LA0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5770_23 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LA0LD_0LE0LG_0RE0RB_0RB0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1RA0RD_0RE0RG_0LE0LB_0LB0LA_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5770_24 : ~halts (TM_from_str "1RB0LC_1RC0RA_0RD1LA_1RE0LA_1LF1LG_---0LE_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_0LD1RA_1LE0RA_1RF1RG_---0RE_1RC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
