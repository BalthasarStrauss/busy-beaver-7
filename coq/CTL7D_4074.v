(* CTL7D_4074.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4074) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4074_00 : ~halts (TM_from_str "1RB0LD_0RC0RE_1RD0LD_1LA0LG_0LE0RF_1RA---_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1LD0RD_1RA0RG_0RE0LF_1LA---_1RD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4074_01 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0RA_1LE0LG_0LA1LF_1LD0LC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0LA_1RE0RG_0RA1RF_1RD0RC_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4074_02 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD0RA_1LE1LF_0LA1RA_1LC0LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD0LA_1RE1RF_0RA1LA_1RC0RG_0LB---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4074_03 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD0LD_0LE0RE_0RA1LF_1LD1LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_0RD0RD_0RE0LE_0LA1RF_1RD1RA_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4074_04 : ~halts (TM_from_str "1RB0LD_0RC1LB_1LD1RE_1LA0LA_---1RF_1LF0RG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RB_1RD1LE_1RA0RA_---1LF_1RF0LG_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4074_05 : ~halts (TM_from_str "1RB0LD_0RC1LC_1LD1RE_1LA0LA_0RG0RF_1RB1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RC_1RD1LE_1RA0RA_0LG0LF_1LB1RG_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4074_06 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LA1RF_0RE0LA_1LF1RG_1LA0RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RD_1RA1LF_0LE0RA_1RF1LG_1RA0LD_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4074_07 : ~halts (TM_from_str "1RB0LD_0RC1LE_1RD0LA_1LA0RB_1RB0LF_1LG0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RE_1LD0RA_1RA0LB_1LB0RF_1RG0LE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4074_08 : ~halts (TM_from_str "1RB0LD_0RC1LE_1RD0RA_1LA0LF_1RB0LB_1RG1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RE_1LD0LA_1RA0RF_1LB0RB_1LG1RG_0RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4074_09 : ~halts (TM_from_str "1RB0LD_0RC1RA_0RD---_1RE1LD_1LA1RF_1RG0LF_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LA_0LD---_1LE1RD_1RA1LF_1LG0RF_0RB1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4074_10 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD0RC_1LA0LE_0LF0LD_1RG1LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD0LC_1RA0RE_0RF0RD_1LG1RD_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4074_11 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RE_1LA1LD_0RG1RF_0LC1RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LC_1RA1LE_1RA1RD_0LG1LF_0RC1LC_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4074_12 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD---_1LA0RE_0LF0RG_0LA0RA_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD---_1RA0LE_0RF0LG_0RA0LA_0RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4074_13 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD0RA_1LA0LA_0LC1RF_0RC1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD0LA_1RA0RA_0RC1LF_0LC1LG_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4074_14 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1LD_1LA0LC_1RE1RF_0RA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1RD_1RA0RC_1LE1LF_0LA0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4074_15 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RB_1LA0LA_0RF0LC_0RG1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LB_1RA0RA_0LF0RC_0LG1RG_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4074_16 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RF_1LA0LA_0LE0RF_0LG1RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LF_1RA0RA_0RE0LF_0RG1LB_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4074_17 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RG_1LA0LA_0LE1RF_0LG0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LG_1RA0RA_0RE1LF_0RG0RE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4074_18 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LD0RA_1LE1LD_0LA1LC_0RG1RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_1RD0LA_1RE1RD_0RA1RC_0LG1LA_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4074_19 : ~halts (TM_from_str "1RB0LD_0RC1RF_1RD0RA_0RE0LG_1LF---_1LG0RB_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_1LD0LA_0LE0RG_1RF---_1RG0LB_1RA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4074_20 : ~halts (TM_from_str "1RB0LD_1LC0LA_1RD0LB_0LG0RE_1RF---_1RA0RF_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RA_1LD0RB_0RG0LE_1LF---_1LA0LF_1LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4074_21 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LF0RD_1LG0LE_0RB1LA_1RG---_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_0RF0LD_1RG0RE_0LB1RA_1LG---_1RE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4074_22 : ~halts (TM_from_str "1RB0LD_1LC1LG_1LD0LB_0RE1RD_1LB1RF_1LA1RF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RG_1RD0RB_0LE1LD_1RB1LF_1RA1LF_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4074_23 : ~halts (TM_from_str "1RB0LD_1LC1RF_1LD1RA_1LE1LB_1RC0LG_1RE1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LF_1RD1LA_1RE1RB_1LC0RG_1LE1RA_---0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4074_24 : ~halts (TM_from_str "1RB0LD_1RC---_1LA1LD_0LF0LE_0LB0LE_1RF0RG_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RA1RD_0RF0RE_0RB0RE_1LF0LG_0LE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
