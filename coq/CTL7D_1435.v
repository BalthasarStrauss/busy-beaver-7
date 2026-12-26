(* CTL7D_1435.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1435) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1435_00 : ~halts (TM_from_str "1RB1RC_0RC1RF_1RD1RG_1LE0LD_1LB1LE_---1LD_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1LD1LG_1RE0RD_1RB1RE_---1RD_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1435_01 : ~halts (TM_from_str "1RB1RC_0RC1RF_1RD1RG_1LE0LD_1LB1LE_---1LD_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1LD1LG_1RE0RD_1RB1RE_---1RD_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1435_02 : ~halts (TM_from_str "1RB1RC_0RC1RF_1RD1RG_1LE0LD_1LB1LE_---1LD_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1LD1LG_1RE0RD_1RB1RE_---1RD_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1435_03 : ~halts (TM_from_str "1RB1RC_0RC1RF_1RD1RG_1LE0LD_1LB1LE_---1LD_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1LD1LG_1RE0RD_1RB1RE_---1RD_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1435_04 : ~halts (TM_from_str "1RB1RC_0RC1RF_1RD1RG_1LE0LD_1LB1LE_---1LD_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1LD1LG_1RE0RD_1RB1RE_---1RD_1LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1435_05 : ~halts (TM_from_str "1RB1RC_0RC1RF_1RD1RG_1LE0LD_1LB1LE_---1LD_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1LD1LG_1RE0RD_1RB1RE_---1RD_1LE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1435_06 : ~halts (TM_from_str "1RB1RC_0RC1RG_1LD0RD_0LE0LD_0RF0LF_1RA1LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LG_1RD0LD_0RE0RD_0LF0RF_1LA1RF_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1435_07 : ~halts (TM_from_str "1RB1RC_0RC1RG_1LD1RA_0LE0LA_0LF0LE_1RC1LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LG_1RD1LA_0RE0RA_0RF0RE_1LC1RD_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1435_08 : ~halts (TM_from_str "1RB1RC_0RC1RG_1RD1RE_1LE0RA_1RA0LF_0LE1LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LG_1LD1LE_1RE0LA_1LA0RF_0RE1RE_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1435_09 : ~halts (TM_from_str "1RB1RC_1LA---_0LF0RD_1LE0RE_1LF0LA_1RG0LD_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA---_0RF0LD_1RE0LE_1RF0RA_1LG0RD_0LA0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1435_10 : ~halts (TM_from_str "1RB1RC_1LA---_0LF1LD_1LC0RE_1RB1RD_0LG0RD_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA---_0RF1RD_1RC0LE_1LB1LD_0RG0LD_1LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1435_11 : ~halts (TM_from_str "1RB1RC_1LA---_0LG0RD_1RE1LF_0RF1RA_1LG1RF_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA---_0RG0LD_1LE1RF_0LF1LA_1RG1LF_0RF0RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1435_12 : ~halts (TM_from_str "1RB1RC_1LA---_0LG0RD_1RE1LF_0RF1RA_1LG1RF_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA---_0RG0LD_1LE1RF_0LF1LA_1RG1LF_0LD0RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1435_13 : ~halts (TM_from_str "1RB1RC_1LA---_0LG0RD_1RE1LG_0RF1RA_1LG1RF_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA---_0RG0LD_1LE1RG_0LF1LA_1RG1LF_0RF0RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1435_14 : ~halts (TM_from_str "1RB1RC_1LA---_1LE0RD_1LC1RA_1LF0LC_1RG0LA_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA---_1RE0LD_1RC1LA_1RF0RC_1LG0RA_1RC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1435_15 : ~halts (TM_from_str "1RB1RC_1LA---_1LE1LD_1LC0RE_0LF1LE_1RG0LG_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA---_1RE1RD_1RC0LE_0RF1RE_1LG0RG_0LD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1435_16 : ~halts (TM_from_str "1RB1RC_1LA---_1LF1RD_0RE1RE_1RC1RA_1LG1LF_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA---_1RF1LD_0LE1LE_1LC1LA_1RG1RF_1LD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1435_17 : ~halts (TM_from_str "1RB1RC_1LA---_1RC1RD_1LE0RA_0LC1LF_0LG0LF_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA---_1LC1LD_1RE0LA_0RC1RF_0RG0RF_0RE0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1435_18 : ~halts (TM_from_str "1RB1RC_1LA---_1RD1LC_0LE0LD_0RF0LC_1RF0RG_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA---_1LD1RC_0RE0RD_0LF0RC_1LF0LG_1LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1435_19 : ~halts (TM_from_str "1RB1RC_1LA---_1RE1LD_1LC0RE_0LF1LE_1RG0LG_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA---_1LE1RD_1RC0LE_0RF1RE_1LG0RG_0LD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1435_20 : ~halts (TM_from_str "1RB1RC_1LA0LA_1LB1LD_---0LE_1RF0LF_0RG1LD_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RA_1RB1RD_---0RE_1LF0RF_0LG1RD_1RA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1435_21 : ~halts (TM_from_str "1RB1RC_1LA0LA_1LB1LD_1LA1RE_0RD1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RA_1RB1RD_1RA1LE_0LD1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1435_22 : ~halts (TM_from_str "1RB1RC_1LA0LB_---1RD_0LE1LG_1LF1LE_1RA0LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RB_---1LD_0RE1RG_1RF1RE_1LA0RF_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1435_23 : ~halts (TM_from_str "1RB1RC_1LA0LB_---1RD_0LE1RG_1LF1LE_1RA0LF_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RB_---1LD_0RE1LG_1RF1RE_1LA0RF_0LA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1435_24 : ~halts (TM_from_str "1RB1RC_1LA0LB_---1RD_0LE1RG_1LF1LE_1RA0LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RB_---1LD_0RE1LG_1RF1RE_1LA0RF_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
