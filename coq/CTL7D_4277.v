(* CTL7D_4277.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4277) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4277_00 : ~halts (TM_from_str "1RB0RB_1RC0RG_1RD0RF_1LE0LD_1RA0LD_1RA---_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LG_1LD0LF_1RE0RD_1LA0RD_1LA---_0LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4277_01 : ~halts (TM_from_str "1RB0RB_1RC1LB_1LD1RA_1LE0LD_1RB1LF_1LG0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RB_1RD1LA_1RE0RD_1LB1RF_1RG0RE_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4277_02 : ~halts (TM_from_str "1RB0RB_1RC1RA_1LD0RE_1LE0LD_1LA1LF_1LG0LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LA_1RD0LE_1RE0RD_1RA1RF_1RG0RE_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4277_03 : ~halts (TM_from_str "1RB0RC_0LA0LB_1RD0LC_1RE1RG_1LF1RA_1LB1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0RB_1LD0RC_1LE1LG_1RF1LA_1RB1RF_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4277_04 : ~halts (TM_from_str "1RB0RC_0LA0RG_1RD---_1LE0LE_0RC0LF_1RA0LE_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0LG_1LD---_1RE0RE_0LC0RF_1LA0RE_0RC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4277_05 : ~halts (TM_from_str "1RB0RC_0RC---_1LD1RF_1LE0LG_0RC0LD_1LD1RA_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_1RD1LF_1RE0RG_0LC0RD_1RD1LA_0RF1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4277_06 : ~halts (TM_from_str "1RB0RC_0RC0RF_1LD0RD_0LE0LD_1RF0LF_1RA1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LF_1RD0LD_0RE0RD_1LF0RF_1LA1LG_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4277_07 : ~halts (TM_from_str "1RB0RC_0RC1LC_1LD1RA_1LE0LF_1RB0LB_1LG0LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RC_1RD1LA_1RE0RF_1LB0RB_1RG0RD_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4277_08 : ~halts (TM_from_str "1RB0RC_0RC1RG_1LC0LD_1LE1LC_0RF1LG_---1RA_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LG_1RC0RD_1RE1RC_0LF1RG_---1LA_1LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4277_09 : ~halts (TM_from_str "1RB0RC_1LA0RA_0LD1LC_1RE0LE_1RF0LG_1LC1LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LA_0RD1RC_1LE0RE_1LF0RG_1RC1RB_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4277_10 : ~halts (TM_from_str "1RB0RC_1LA0RF_1RE1LD_0LC0LD_1RA0LD_1RB0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LF_1LE1RD_0RC0RD_1LA0RD_1LB0LG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4277_11 : ~halts (TM_from_str "1RB0RC_1LB0RC_1RD1LC_1RG1LE_---0LF_1RD0LD_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB0LC_1LD1RC_1LG1RE_---0RF_1LD0RD_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4277_12 : ~halts (TM_from_str "1RB0RC_1LC0LA_1RD1RD_1RE1LD_0RG0LF_0LB0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RA_1LD1LD_1LE1RD_0LG0RF_0RB0RE_1LA---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4277_13 : ~halts (TM_from_str "1RB0RC_1LC0LB_1RE1RD_---1LB_1RF0RF_1RA0RG_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RB_1LE1LD_---1RB_1LF0LF_1LA0LG_0LE0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4277_14 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RF0LD_1LE0LC_1LC0RC_0RA0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1LF0RD_1RE0RC_1RC0LC_0LA0LG_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4277_15 : ~halts (TM_from_str "1RB0RC_1LC0LE_0RF0LD_1RA0LC_---1LD_1LA1RG_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_0LF0RD_1LA0RC_---1RD_1RA1LG_1RE0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4277_16 : ~halts (TM_from_str "1RB0RC_1LC0RC_1LE0RD_0RA1LA_1LF0LB_0LA0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LC_1RE0LD_0LA1RA_1RF0RB_0RA0RG_1RE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4277_17 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RA1LD_1RA0LE_0RF0LB_0LA---_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_1LA1RD_1LA0RE_0LF0RB_0RA---_0RD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4277_18 : ~halts (TM_from_str "1RB0RC_1LC1LA_1LG1RD_0RB1LE_---0LF_1RD0LD_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RA_1RG1LD_0LB1RE_---0RF_1LD0RD_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4277_19 : ~halts (TM_from_str "1RB0RC_1LC1LG_1LG1RD_0RC1LE_---0LF_1RA0LD_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RG_1RG1LD_0LC1RE_---0RF_1LA0RD_0RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4277_20 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RA0LD_1LE1LF_0LB1LE_1LA1LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1LA0RD_1RE1RF_0RB1RE_1RA1RG_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4277_21 : ~halts (TM_from_str "1RB0RC_1LC1RE_1LF0LD_1RA1LG_0LA---_1RF0LG_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_1RF0RD_1LA1RG_0RA---_1LF0RG_0RC0LD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4277_22 : ~halts (TM_from_str "1RB0RC_1RC0LG_1LA0RD_1LE0LA_0LF---_0RB1LG_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RG_1RA0LD_1RE0RA_0RF---_0LB1RG_0RB0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4277_23 : ~halts (TM_from_str "1RB0RC_1RC0RA_1LD0LG_1RE1LE_1RB0LF_1LE0LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LA_1RD0RG_1LE1RE_1LB0RF_1RE0RE_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4277_24 : ~halts (TM_from_str "1RB0RC_1RC1LE_1LA1RD_0RC1LG_0LF1LE_1RD0LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RE_1RA1LD_0LC1RG_0RF1RE_1LD0RD_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
