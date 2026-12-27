(* CTL7D_4571.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4571) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4571_00 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LD0RG_1LE1LA_1LF0LE_1RG---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RD_1RD0LG_1RE1RA_1RF0RE_1LG---_0LG1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4571_01 : ~halts (TM_from_str "1RB0RB_1LC1LD_1LA0LD_0LE1LG_1RF---_0RF0RC_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RD_1RA0RD_0RE1RG_1LF---_0LF0LC_1LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4571_02 : ~halts (TM_from_str "1RB0RC_1LA0RE_1LD0LC_1LA---_0RE0RF_1LG0LD_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LE_1RD0RC_1RA---_0LE0LF_1RG0RD_0RG1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4571_03 : ~halts (TM_from_str "1RB0RC_1LC0LD_0RE0LD_1LA1LB_1RB1RF_0RE0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_0LE0RD_1RA1RB_1LB1LF_0LE0LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4571_04 : ~halts (TM_from_str "1RB0RC_1RC1LE_1LD1RG_---0RB_0LE1LF_0LA0LF_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RE_1RD1LG_---0LB_0RE1RF_0RA0RF_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4571_05 : ~halts (TM_from_str "1RB0RD_1LC0RG_1LD0LB_1RE1LF_0RA1RE_0RC0RC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_1RD0RB_1LE1RF_0LA1LE_0LC0LC_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4571_06 : ~halts (TM_from_str "1RB0RD_1LC1RA_0RB0LC_1RE0RA_1LF---_0LG0LF_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_0LB0RC_1LE0LA_1RF---_0RG0RF_1LB1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4571_07 : ~halts (TM_from_str "1RB0RD_1RC0LD_0RD0LG_1LE0LA_0LF---_0RB0LB_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RD_0LD0RG_1RE0RA_0RF---_0LB0RB_1LF1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4571_08 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LE1LD_0RE0LB_1RA1RC_1RG---_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RE1RD_0LE0RB_1LA1LC_1LG---_0RA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4571_09 : ~halts (TM_from_str "1RB0RE_1LC0LG_---0LD_1LE1RF_1RA0LB_1RD0RE_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_---0RD_1RE1LF_1LA0RB_1LD0LE_1LA1RG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4571_10 : ~halts (TM_from_str "1RB0RE_1RC0LE_1LC1RD_0RB0RE_1LF0LA_0LG---_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RE_1RC1LD_0LB0LE_1RF0RA_0RG---_0LB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4571_11 : ~halts (TM_from_str "1RB0RE_1RC0RB_1RD1LA_0LE1LB_---0LF_1LF0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LB_1LD1RA_0RE1RB_---0RF_1RF0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4571_12 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0LA_1LE0LD_0LA0LG_1RF0RE_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD0RA_1RE0RD_0RA0RG_1LF0LE_0RE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4571_13 : ~halts (TM_from_str "1RB0RG_0LC0LF_0RF1LD_1RD1LE_1RC1LB_1RA0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RF_0LF1RD_1LD1RE_1LC1RB_1LA0RB_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4571_14 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RE1RD_1LF1RC_0RF0RD_1LA1LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_1LE1LD_1RF1LC_0LF0LD_1RA1RB_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4571_15 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LD_0RE1LC_0RB1RF_1RB1RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RD0RD_0LE1RC_0LB1LF_1LB1LE_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4571_16 : ~halts (TM_from_str "1RB1LB_0LC1RE_1LD0LB_1RA0LG_0RE0RF_1RC---_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LE_1RD0RB_1LA0RG_0LE0LF_1LC---_0RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4571_17 : ~halts (TM_from_str "1RB1LB_1LA1LC_1LF0RD_1RE1LD_---1RC_1LG0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA1RC_1RF0LD_1LE1RD_---1LC_1RG0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4571_18 : ~halts (TM_from_str "1RB1LB_1LB1LC_1LD0RE_0RE0LG_1RF1LE_---1RC_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RB1RC_1RD0LE_0LE0RG_1LF1RE_---1LC_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4571_19 : ~halts (TM_from_str "1RB1LB_1RC0LE_0RD0LA_1LE0RF_0LA0LE_0RG---_0RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_0LD0RA_1RE0LF_0RA0RE_0LG---_0LG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4571_20 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0LF_0RD0RE_1LF0LB_1LG---_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB0RF_0LD0LE_1RF0RB_1RG---_0LC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4571_21 : ~halts (TM_from_str "1RB1LC_1LC1RD_---1LD_1LE0RF_1RB0LG_1RC1LE_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_---1RD_1RE0LF_1LB0RG_1LC1RE_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4571_22 : ~halts (TM_from_str "1RB1LC_1RC0LE_1LC0LD_0LG1LE_1LF0RA_1RA---_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RE_1RC0RD_0RG1RE_1RF0LA_1LA---_0LF1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4571_23 : ~halts (TM_from_str "1RB1LC_1RC0RA_0LC1LD_0LG1RE_0RE0RF_1RG---_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LA_0RC1RD_0RG1LE_0LE0LF_1LG---_1RB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4571_24 : ~halts (TM_from_str "1RB1LD_1RC0LB_1LD1RF_---1LE_0RF1LA_1LB1RG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RB_1RD1LF_---1RE_0LF1RA_1RB1LG_1LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
