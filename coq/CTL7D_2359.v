(* CTL7D_2359.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2359) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2359_00 : ~halts (TM_from_str "1RB0RE_1LC1LF_0RA1RD_0RC1LE_0LF0LB_0LG1RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RF_0LA1LD_0LC1RE_0RF0RB_0RG1LC_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2359_01 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LE1RD_0RB1LA_0LF1LE_1RG0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_1RE1LD_0LB1RA_0RF1RE_1LG0RD_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2359_02 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD0LB_0RA1LE_0LB0LF_1RF1RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD0RB_0LA1RE_0RB0RF_1LF1LD_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2359_03 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0LG_1RE1LD_1RF1LE_1LC1RA_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1LD0RG_1LE1RD_1LF1RE_1RC1LA_1RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2359_04 : ~halts (TM_from_str "1RB0RE_1RC0LG_1LD0RE_1LB0LA_1RF---_0RG0RF_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_1RD0LE_1RB0RA_1LF---_0LG0LF_0RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2359_05 : ~halts (TM_from_str "1RB0RE_1RC1LB_1LD1LC_1RE0LB_0RF1RA_0RA1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RB_1RD1RC_1LE0RB_0LF1LA_0LA1LG_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2359_06 : ~halts (TM_from_str "1RB0RE_1RC1RB_0RD1RE_1RE---_0LF0LG_1RG1LF_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LB_0LD1LE_1LE---_0RF0RG_1LG1RF_0LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2359_07 : ~halts (TM_from_str "1RB0RF_0LC---_1LD1LC_1RE1LG_0RG1RA_0RC0RD_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1RD1RC_1LE1RG_0LG1LA_0LC0LD_1RB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2359_08 : ~halts (TM_from_str "1RB0RF_0LC0LD_0LF1LA_---0RE_1LC0LA_1RG0LG_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RD_0RF1RA_---0LE_1RC0RA_1LG0RG_1LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2359_09 : ~halts (TM_from_str "1RB0RF_0LC0LF_0LG0RD_1RE---_1LB1RA_0RC0LE_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RF_0RG0LD_1LE---_1RB1LA_0LC0RE_1RF0RB") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2359_10 : ~halts (TM_from_str "1RB0RF_0LC0RA_---1LD_0LE1LG_1RA1LE_1RC1LD_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LA_---1RD_0RE1RG_1LA1RE_1LC1RD_0RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2359_11 : ~halts (TM_from_str "1RB0RF_0LC0RA_1LE1LD_1LC0RG_1RB0LC_---1RD_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LA_1RE1RD_1RC0LG_1LB0RC_---1LD_0LE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2359_12 : ~halts (TM_from_str "1RB0RF_0LC0RF_1RD1LC_1RE0LD_1RA0RG_1RC1LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LF_1LD1RC_1LE0RD_1LA0LG_1LC1RA_---1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2359_13 : ~halts (TM_from_str "1RB0RF_0LC1LB_0LD1LB_1RE0RB_1RD0RA_1RG1RD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RB_0RD1RB_1LE0LB_1LD0LA_1LG1LD_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2359_14 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD---_1LE0LE_1RB0LD_0LG0LD_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD---_1RE0RE_1LB0RD_0RG0RD_1LF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2359_15 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD0RG_1LE0LE_1RB0LD_0LD0LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD0LG_1RE0RE_1LB0RD_0RD0RD_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2359_16 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA---_1LE0RA_1LF1LA_0LG0LE_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA---_1RE0LA_1RF1RA_0RG0RE_0LC1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2359_17 : ~halts (TM_from_str "1RB0RF_0RC0RG_1LD1LG_1LE0LC_1RA0RD_---1RA_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LG_1RD1RG_1RE0RC_1LA0LD_---1LA_1RC1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2359_18 : ~halts (TM_from_str "1RB0RF_0RC1RC_1LD0RA_1RB1LE_0LA0LD_1RG1LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LC_1RD0LA_1LB1RE_0RA0RD_1LG1RF_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2359_19 : ~halts (TM_from_str "1RB0RF_1LC---_1LD0LC_1LE0RE_0RA1LF_0LC0LG_1RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RD0RC_1RE0LE_0LA1RF_0RC0RG_1LG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2359_20 : ~halts (TM_from_str "1RB0RF_1LC---_1RE1LD_0LC0RE_0RA0LF_0LC1RG_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1LE1RD_0RC0LE_0LA0RF_0RC1LG_0RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2359_21 : ~halts (TM_from_str "1RB0RF_1LC0LB_---0LD_1RE1LG_0RF1LC_1LG1RE_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_---0RD_1LE1RG_0LF1RC_1RG1LE_0RA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2359_22 : ~halts (TM_from_str "1RB0RF_1LC0LC_1LD0LB_1RE0LC_1RA0RD_1RG---_0RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_1RD0RB_1LE0RC_1LA0LD_1LG---_0LC0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2359_23 : ~halts (TM_from_str "1RB0RF_1LC0LF_1LD0LC_0LE1LG_1RF---_1RA0RD_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_1RD0RC_0RE1RG_1LF---_1LA0LD_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2359_24 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RG0LD_1RE1LD_0RF1LG_1RA0LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_0LG0RD_1LE1RD_0LF1RG_1LA0RF_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
