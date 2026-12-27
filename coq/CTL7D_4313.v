(* CTL7D_4313.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4313) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4313_00 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LD0LB_0LE1LC_1RD1RE_1RA0RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RD0RB_0RE1RC_1LD1LE_1LA0LG_---0RD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4313_01 : ~halts (TM_from_str "1RB1RC_1RC0LE_0RD0LD_1LE1RG_1LB1LF_0LB0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RE_0LD0RD_1RE1LG_1RB1RF_0RB0RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4313_02 : ~halts (TM_from_str "1RB1RC_1RC0LE_0RD0LD_1LE1RG_1LB1LF_0LB0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RE_0LD0RD_1RE1LG_1RB1RF_0RB0LE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4313_03 : ~halts (TM_from_str "1RB1RC_1RC0LE_0RD0LD_1LE1RG_1LB1LF_1RE0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RE_0LD0RD_1RE1LG_1RB1RF_1LE0RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4313_04 : ~halts (TM_from_str "1RB1RC_1RC0LE_0RD1RA_1LE1RG_1LB1LF_0LB0LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RE_0LD1LA_1RE1LG_1RB1RF_0RB0RB_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4313_05 : ~halts (TM_from_str "1RB1RC_1RC0LE_0RD1RA_1LE1RG_1LB1LF_0LB0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RE_0LD1LA_1RE1LG_1RB1RF_0RB0RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4313_06 : ~halts (TM_from_str "1RB1RC_1RC0LE_0RD1RA_1LE1RG_1LB1LF_0LB0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RE_0LD1LA_1RE1LG_1RB1RF_0RB0LE_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4313_07 : ~halts (TM_from_str "1RB1RC_1RC0LE_0RD1RA_1LE1RG_1LB1LF_0LB0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RE_0LD1LA_1RE1LG_1RB1RF_0RB0LE_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4313_08 : ~halts (TM_from_str "1RB1RC_1RC0LE_0RD1RA_1LE1RG_1LB1LF_0LB0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RE_0LD1LA_1RE1LG_1RB1RF_0RB0LE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4313_09 : ~halts (TM_from_str "1RB1RC_1RC0LE_0RD1RA_1LE1RG_1LB1LF_1RE0LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RE_0LD1LA_1RE1LG_1RB1RF_1LE0RB_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4313_10 : ~halts (TM_from_str "1RB1RC_1RC0LE_0RD1RA_1LE1RG_1LB1LF_1RE0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RE_0LD1LA_1RE1LG_1RB1RF_1LE0RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4313_11 : ~halts (TM_from_str "1RB1RC_1RC0LF_1LD1RA_1LB1LE_0LG0LD_---0RB_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RF_1RD1LA_1RB1RE_0RG0RD_---0LB_0RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4313_12 : ~halts (TM_from_str "1RB1RC_1RC1RD_1LD1RG_1RE0LD_1LF0RC_1LD0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LD_1RD1LG_1LE0RD_1RF0LC_1RD0RF_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4313_13 : ~halts (TM_from_str "1RB1RD_0LC1RD_1LE0RD_1LB0LF_1RF0LE_1RA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LD_1RE0LD_1RB0RF_1LF0RE_1LA1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4313_14 : ~halts (TM_from_str "1RB1RD_0LC1RD_1LE0RD_1LB0RE_1RF0LE_1RA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LD_1RE0LD_1RB0LE_1LF0RE_1LA1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4313_15 : ~halts (TM_from_str "1RB1RD_0LC1RF_0LA1RC_1LE0RD_0LE1LA_0RC0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LF_0RA1LC_1RE0LD_0RE1RA_0LC0LG_0RC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4313_16 : ~halts (TM_from_str "1RB1RD_0RC1RB_1RD1RF_0LE1LD_1LA1LE_---1RG_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LB_1LD1LF_0RE1RD_1RA1RE_---1LG_1LC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4313_17 : ~halts (TM_from_str "1RB1RD_0RC1RF_1LD---_1LE0RD_0LE1LA_0RG1LD_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LF_1RD---_1RE0LD_0RE1RA_0LG1RD_0RA1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4313_18 : ~halts (TM_from_str "1RB1RD_1LC0RA_0RF0LD_1LE0LB_0LC1LE_1RG---_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0LF0RD_1RE0RB_0RC1RE_1LG---_1RA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4313_19 : ~halts (TM_from_str "1RB1RD_1LC1RA_0LD1LD_0RE0LC_0RF0LF_0LG---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_0RD1RD_0LE0RC_0LF0RF_0RG---_1LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4313_20 : ~halts (TM_from_str "1RB1RD_1RC0LE_0RD1RE_1LB1RC_1RF0LB_1LE0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RE_0LD1LE_1RB1LC_1LF0RB_1RE0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4313_21 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LD1RA_1RA0LE_0LF1LE_0LC0LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_1RD1LA_1LA0RE_0RF1RE_0RC0RB_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4313_22 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD1LF_0LA1LD_1RC0LB_1RA0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LA_1RD1RF_0RA1RD_1LC0RB_1LA0RG_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4313_23 : ~halts (TM_from_str "1RB1RE_1LC0LA_1LD0LB_1RA---_1RG0RF_1RE0LC_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_1RD0RB_1LA---_1LG0LF_1LE0RC_1RF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4313_24 : ~halts (TM_from_str "1RB1RE_1LC0LD_1RA0LD_0LB0RA_1RC1RF_1LB1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_1LA0RD_0RB0LA_1LC1LF_1RB1LG_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
