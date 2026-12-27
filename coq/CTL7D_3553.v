(* CTL7D_3553.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3553) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3553_00 : ~halts (TM_from_str "1RB1LF_1LC0RA_---1LD_1LE0LE_1RB0LD_0RG1RB_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_---1RD_1RE0RE_1LB0RD_0LG1LB_1LC1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3553_01 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RE1LD_1RC0LE_0LD1LA_1LG1RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_0LE1RD_1LC0RE_0RD1RA_1RG1LB_---0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3553_02 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1RD_---1RE_0RB0RG_1RD0LG_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1LD_---1LE_0LB0LG_1LD0RG_0LB0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3553_03 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RD0LC_1LA---_1LA1RE_1LC1LG_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0LD0RC_1RA---_1RA1LE_1RC1RG_1LF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3553_04 : ~halts (TM_from_str "1RB1LF_1LC1LB_1RD0LB_1RE1RD_1LF0RC_0LG0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RB_1LD0RB_1LE1LD_1RF0LC_0RG0RA_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3553_05 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LE1LD_1LA1LE_1RG1RA_1RB0LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_1RE1RD_1RA1RE_1LG1LA_1LB0RC_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3553_06 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LA0LC_0RE---_0RF1RE_0LC1LG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_1RA0RC_0LE---_0LF1LE_0RC1RG_1RA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3553_07 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LA0LC_0RE0RF_1LA1RA_0LA0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_1RA0RC_0LE0LF_1RA1LA_0RA0LG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3553_08 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RG0LD_1LA0LB_1LB0RA_0LD0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1LG0RD_1RA0RB_1RB0LA_0RD0RC_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3553_09 : ~halts (TM_from_str "1RB1LF_1LC1RG_1LD0LC_1RE0LB_0RA0LF_1RD0RF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_1RD0RC_1LE0RB_0LA0RF_1LD0LF_0LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3553_10 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0RD_0RE1LG_1LF0RB_0LA1RG_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD0LD_0LE1RG_1RF0LB_0RA1LG_0LF0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3553_11 : ~halts (TM_from_str "1RB1LF_1RC0LA_0RD1RD_1LE0RE_0LB0LA_1LE1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RA_0LD1LD_1RE0LE_0RB0RA_1RE1RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3553_12 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD1LE_1RE---_1LF1LC_1RB0LG_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD1RE_1LE---_1RF1RC_1LB0RG_1RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3553_13 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD1LG_0LE1RG_1LA0LA_0LB1LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD1RG_0RE1LG_1RA0RA_0RB1RE_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3553_14 : ~halts (TM_from_str "1RB1LF_1RC1LD_0LD0RF_1RG1LE_0RE0LA_1LA1LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RD_0RD0LF_1LG1RE_0LE0RA_1RA1RD_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3553_15 : ~halts (TM_from_str "1RB1LF_1RC1RA_1LD0RB_1LG0LE_1LA1RC_1RD0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LA_1RD0LB_1RG0RE_1RA1LC_1LD0RC_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3553_16 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RF_1LA1LD_0RB1RE_0LD1RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1RD0LF_1RA1RD_0LB1LE_0RD1LG_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3553_17 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD1RF_1RA0LE_1RG0LD_0LF0RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1RD1LF_1LA0RE_1LG0RD_0RF0LD_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3553_18 : ~halts (TM_from_str "1RB1LG_0LC0RD_1LA1RD_0LE1RG_1RF1LB_0RA---_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LD_1RA1LD_0RE1LG_1LF1RB_0LA---_1RE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3553_19 : ~halts (TM_from_str "1RB1LG_0RC0LC_1LD1RA_0RE0LD_1LD1LF_0LA---_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RC_1RD1LA_0LE0RD_1RD1RF_0RA---_1LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3553_20 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LA0LG_1RC1LE_---0LF_1RD0LD_0LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RD_1RA0RG_1LC1RE_---0RF_1LD0RD_0RF0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3553_21 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0RA_0LE---_1LF0LB_1RA0LC_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LB_1RD0LA_0RE---_1RF0RB_1LA0RC_0RE0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3553_22 : ~halts (TM_from_str "1RB1LG_0RC0RD_1LA1LC_1RE1RD_1RF1LB_0RG---_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LD_1RA1RC_1LE1LD_1LF1RB_0LG---_1RC0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3553_23 : ~halts (TM_from_str "1RB1LG_0RC1RE_0RD1RA_0LE0LA_1LF---_0LA0LF_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LE_0LD1LA_0RE0RA_1RF---_0RA0RF_0RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3553_24 : ~halts (TM_from_str "1RB1LG_1LC0RC_0RA0LD_1LE0LA_1LF0LB_1LB1LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_0LA0RD_1RE0RA_1RF0RB_1RB1RE_1LB---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
