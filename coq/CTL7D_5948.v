(* CTL7D_5948.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5948) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5948_00 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1LF_1RD0LE_0LF1LF_0RB0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD1RF_1LD0RE_0RF1RF_0LB0RG_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5948_01 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0LE_1LE0LB_0LF1LA_1RB0RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1RD0RE_1RE0RB_0RF1RA_1LB0LG_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5948_02 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0LA_0RE1LC_0RA1RE_0RG---_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD0RA_0LE1RC_0LA1LE_0LG---_1LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5948_03 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0LB_0RE1LC_0RB---_1RB0RG_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD0RB_0LE1RC_0LB---_1LB0LG_0RD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5948_04 : ~halts (TM_from_str "1RB0LC_1LC1RB_0RD1LA_0RE---_1RF0LE_1RG0RD_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_0LD1RA_0LE---_1LF0RE_1LG0LD_1LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5948_05 : ~halts (TM_from_str "1RB0LC_1LC1RE_0RD0LD_0RB1LA_1RA0RF_1LD1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0LD0RD_0LB1RA_1LA0LF_1RD1LG_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5948_06 : ~halts (TM_from_str "1RB0LC_1RC0LA_1LD0RB_0RG1LE_1LF1LB_---0LD_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RA_1RD0LB_0LG1RE_1RF1RB_---0RD_0LC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5948_07 : ~halts (TM_from_str "1RB0LC_1RC0RA_1RD1LA_0LE---_0RB1LF_1RG1LE_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1LD1RA_0RE---_0LB1RF_1LG1RE_1LA1LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5948_08 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1LF0LE_---0LD_0LA0LF_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD0LA_1RF0RE_---0RD_0RA0RF_1RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5948_09 : ~halts (TM_from_str "1RB0LC_1RC1RA_1RD1LC_0LE0RE_1RB1LF_0LD0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LA_1LD1RC_0RE0LE_1LB1RF_0RD0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5948_10 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RA_1LE0LD_0LA0LE_1RG---_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD0LA_1RE0RD_0RA0RE_1LG---_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5948_11 : ~halts (TM_from_str "1RB0LD_0RC0LE_1LD0LF_1LE0RC_0LF0RA_0RA1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RE_1RD0RF_1RE0LC_0RF0LA_0LA1RG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5948_12 : ~halts (TM_from_str "1RB0LD_0RC1LA_1RD0RC_1LE0LG_1LB1RF_1RC1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RA_1LD0LC_1RE0RG_1RB1LF_1LC1LE_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5948_13 : ~halts (TM_from_str "1RB0LD_1LC0LF_1LA0RD_1LE0RE_1LB1LG_1LB1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RF_1RA0LD_1RE0LE_1RB1RG_1RB1LG_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5948_14 : ~halts (TM_from_str "1RB0LD_1LC0RB_1RA1LB_---1LE_1RF0LA_1RG1RF_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LB_1LA1RB_---1RE_1LF0RA_1LG1LF_1RA0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5948_15 : ~halts (TM_from_str "1RB0LD_1LC1RA_0LF1LA_0LF1LE_0LG1LC_1RG0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LA_0RF1RA_0RF1RE_0RG1RC_1LG0LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5948_16 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RC1LA_1RB1LE_0LC1LF_0RG0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0LC1RA_1LB1RE_0RC1RF_0LG0RG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5948_17 : ~halts (TM_from_str "1RB0LD_1LC1RD_1LC1LA_0RG0LE_0RF1LE_---1RD_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LD_1RC1RA_0LG0RE_0LF1RE_---1LD_0LC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5948_18 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LA---_1LG1LE_1LF1RG_1LA1RF_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_0RA---_1RG1RE_1RF1LG_1RA1LF_0LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5948_19 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA---_0LD1RA_1LE0RF_0RC0RG_0LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA---_0RD1LA_1RE0LF_0LC0LG_0RF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5948_20 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RF_0LD1RA_1LE0RC_1RG0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LF_0RD1LA_1RE0LC_1LG0LB_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5948_21 : ~halts (TM_from_str "1RB0LD_1RC0RE_1RD0RG_1LA0LD_0RF---_0LB0RA_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1LD0LG_1RA0RD_0LF---_0RB0LA_1LD0LD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5948_22 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RF_0LE1LD_0RA1LC_0LB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LF_0RE1RD_0LA1RC_0RB1LG_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5948_23 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LA0RD_---1LE_0RF1LG_1LA1RA_1LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_0RA0LD_---1RE_0LF1RG_1RA1LA_1RC1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5948_24 : ~halts (TM_from_str "1RB0LE_0LC1RB_1LA0RD_1RC0RE_0LF0LG_0RG1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LB_1RA0LD_1LC0LE_0RF0RG_0LG1RE_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
