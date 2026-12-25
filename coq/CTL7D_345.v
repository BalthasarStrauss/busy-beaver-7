(* CTL7D_345.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 345) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_345_00 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LE1LD_0LB---_1LF1LE_1LA1RA_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_0RE1RD_0RB---_1RF1RE_1RA1LA_1LB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_345_01 : ~halts (TM_from_str "1RB0LE_1LC0RG_0RD0LC_0LE1RF_0LF1LD_0RB0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_0LD0RC_0RE1LF_0RF1RD_0LB0RE_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_345_02 : ~halts (TM_from_str "1RB0LE_1LC0RG_0RE1RD_1RA0RC_0LB0LF_1LA1LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_0LE1LD_1LA0LC_0RB0RF_1RA1RE_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_345_03 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LB0RD_0RB1RE_1LF0RD_0LA0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1RB0LD_0LB1LE_1RF0LD_0RA0RG_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_345_04 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LC0RD_0RB1RE_1LF0RD_0LA0LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1RC0LD_0LB1LE_1RF0LD_0RA0RE_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_345_05 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LC0RD_0RB1RE_1LF0RD_0LA0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1RC0LD_0LB1LE_1RF0LD_0RA0RG_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_345_06 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LD0LC_1RA0LD_0LD0RF_1RF0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1RD0RC_1LA0RD_0RD0LF_1LF0LA_0RF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_345_07 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LE0LD_0LB0RB_1RF0LB_---0RD_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1RE0RD_0RB0LB_1LF0RB_---0LD_0RA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_345_08 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LE1LD_0LB---_1LF1RF_1LA1LF_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1RE1RD_0RB---_1RF1LF_1RA1RF_1LB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_345_09 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RD0LB_0RE0LD_0RF1RB_1RA---_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1LD0RB_0LE0RD_0LF1LB_1LA---_0RC1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_345_10 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RF0LD_1LE1LD_1RA1LC_---0RE_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1LF0RD_1RE1RD_1LA1RC_---0LE_0LD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_345_11 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RF0LD_1LE1LD_1RA1LC_---0RE_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1LF0RD_1RE1RD_1LA1RC_---0LE_1RC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_345_12 : ~halts (TM_from_str "1RB0LE_1LC1LB_---0RD_0RG1RE_1LF0RD_0LA0LE_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RB_---0LD_0LG1LE_1RF0LD_0RA0RE_1RA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_345_13 : ~halts (TM_from_str "1RB0LE_1LC1LB_---1LD_1LE1RF_0RF1RE_1RA0LG_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RB_---1RD_1RE1LF_0LF1LE_1LA0RG_1RF1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_345_14 : ~halts (TM_from_str "1RB0LE_1LC1LB_1LA0RD_1RA1RC_1LF0RG_0LA0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RB_1RA0LD_1LA1LC_1RF0LG_0RA0RE_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_345_15 : ~halts (TM_from_str "1RB0LE_1LC1LB_1RA1LD_0LB0LG_1RF1LE_0RA0RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RB_1LA1RD_0RB0RG_1LF1RE_0LA0LE_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_345_16 : ~halts (TM_from_str "1RB0LE_1LC1LB_1RD1LA_1RG0RA_1LF---_1LD0LC_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RB_1LD1RA_1LG0LA_1RF---_1RD0RC_1RG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_345_17 : ~halts (TM_from_str "1RB0LE_1LC1LC_1LD0LB_1RE0LC_1RA1RF_0LF1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RC_1RD0RB_1LE0RC_1LA1LF_0RF1LG_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_345_18 : ~halts (TM_from_str "1RB0LE_1LC1LC_1LD0LB_1RE0LC_1RA1RF_0RD1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RC_1RD0RB_1LE0RC_1LA1LF_0LD1LG_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_345_19 : ~halts (TM_from_str "1RB0LE_1LC1LD_0RF0LD_1LE1LB_1RC1LA_0RG1RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RD_0LF0RD_1RE1RB_1LC1RA_0LG1LE_1LB---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_345_20 : ~halts (TM_from_str "1RB0LE_1LC1LD_0RF0LD_1LE1LB_1RC1LA_1RG1RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RD_0LF0RD_1RE1RB_1LC1RA_1LG1LE_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_345_21 : ~halts (TM_from_str "1RB0LE_1LC1LD_0RF0LD_1LE1LB_1RC1LA_1RG1RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RD_0LF0RD_1RE1RB_1LC1RA_1LG1LE_1RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_345_22 : ~halts (TM_from_str "1RB0LE_1LC1LE_1LD0LB_1LE1RC_0RA0RF_0RG1RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RE_1RD0RB_1RE1LC_0LA0LF_0LG1LE_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_345_23 : ~halts (TM_from_str "1RB0LE_1LC1LF_---0RD_0RG1RE_1LA0RD_1LB0LA_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RF_---0LD_0LG1LE_1RA0LD_1RB0RA_1RF0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_345_24 : ~halts (TM_from_str "1RB0LE_1LC1LF_0RD1LB_0RA0RE_1RD0LF_0LB0LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RF_0LD1RB_0LA0LE_1LD0RF_0RB0RG_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
