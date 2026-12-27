(* CTL7D_5639.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5639) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5639_00 : ~halts (TM_from_str "1RB1RE_1LC1LF_0LE1LD_1LC0LG_1RA0LB_0RA1LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_0RE1RD_1RC0RG_1LA0RB_0LA1RB_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5639_01 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LE0LD_1LB---_0LF0LE_1RG0RF_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_1RE0RD_1RB---_0RF0RE_1LG0LF_0LA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5639_02 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RD0LB_1LG0RE_1RB1RD_---0LG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_1LD0RB_1RG0LE_1LB1LD_---0RG_1LC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5639_03 : ~halts (TM_from_str "1RB1RE_1RC0LD_1LD0RB_0RF0LE_1LG1LC_1RA1RF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RD_1RD0LB_0LF0RE_1RG1RC_1LA1LF_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5639_04 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD0LF_0LC1RA_1LC0RE_0RA1LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LG_1RD0RF_0RC1LA_1RC0LE_0LA1RF_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5639_05 : ~halts (TM_from_str "1RB1RF_0LC0RA_1LG1LD_0LE1RA_1RE1LC_1LE1RB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LA_1RG1RD_0RE1LA_1LE1RC_1RE1LB_---1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5639_06 : ~halts (TM_from_str "1RB1RF_0RC---_1LB1RD_1LE1LF_0LE1RA_1LC1LG_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1RB1LD_1RE1RF_0RE1LA_1RC1RG_0LD0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5639_07 : ~halts (TM_from_str "1RB1RF_1LC---_0LE0LD_0RB0LC_0RF0RB_0RG1RF_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0RE0RD_0LB0RC_0LF0LB_0LG1LF_0RA1LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5639_08 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RB1LD_0LE---_0LC0LG_1RG0LF_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0LB1RD_0RE---_0RC0RG_1LG0RF_1RE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5639_09 : ~halts (TM_from_str "1RB1RF_1LC0RF_1LD0LC_1LE1LA_0RB0LG_1LB0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_1RD0RC_1RE1RA_0LB0RG_1RB0LA_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5639_10 : ~halts (TM_from_str "1RB1RF_1LC1LE_0RA1LD_0LC0LG_1RF0RF_1LG0RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_0LA1RD_0RC0RG_1LF0LF_1RG0LB_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5639_11 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RD0LB_0LG1RE_0RA0RC_0RD0LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1LD0RB_0RG1LE_0LA0LC_0LD0RE_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5639_12 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RD0LB_0LG1RE_0RA0RC_0RD1LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1LD0RB_0RG1LE_0LA0LC_0LD1RE_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5639_13 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RE0LD_1LB---_0RA1RE_0LE0LC_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RG_1LE0RD_1RB---_0LA1LE_0RE0RC_0RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5639_14 : ~halts (TM_from_str "1RB1RF_1RC0LG_1RD0LB_1LE1RA_0RF0LE_1RG---_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RG_1LD0RB_1RE1LA_0LF0RE_1LG---_1LA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5639_15 : ~halts (TM_from_str "1RB1RF_1RC0RF_1LD1RE_1LB1LD_---1RA_0RB0LG_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LF_1RD1LE_1RB1RD_---1LA_0LB0RG_0LC1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5639_16 : ~halts (TM_from_str "1RB1RF_1RC1RA_0LD0RB_0LF1LE_0RA0LF_1RA0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LA_0RD0LB_0RF1RE_0LA0RF_1LA0RG_---0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5639_17 : ~halts (TM_from_str "1RB1RG_0LB0RC_1RD---_1LE0LF_0RF0LD_0RG1LG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB0LC_1LD---_1RE0RF_0LF0RD_0LG1RG_1LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5639_18 : ~halts (TM_from_str "1RB1RG_0RC0LF_1LD0LB_1LE1RA_0RF1LC_---0RG_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RF_1RD0RB_1RE1LA_0LF1RC_---0LG_1RB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5639_19 : ~halts (TM_from_str "1RB1RG_0RC0RE_1LD---_0LD1RA_1LF0RB_1LE0RA_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LE_1RD---_0RD1LA_1RF0LB_1RE0LA_0LE0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5639_20 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LD1LA_1LE0LF_0LB1LF_1RA1LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LG_1RD1RA_1RE0RF_0RB1RF_1LA1RC_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5639_21 : ~halts (TM_from_str "1RB1RG_1LC0LD_1RE0LD_0LB0RC_0RA0RF_0LC0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_1LE0RD_0RB0LC_0LA0LF_0RC0RD_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5639_22 : ~halts (TM_from_str "1RB1RG_1LC0RC_0RD0LC_0LE0RA_1LF---_1RD0LG_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_0LD0RC_0RE0LA_1RF---_1LD0RG_1RC1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5639_23 : ~halts (TM_from_str "1RB1RG_1LC1RE_0LD1LD_0RE0LC_1RF0RB_1RA1RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_0RD1RD_0LE0RC_1LF0LB_1LA1LE_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5639_24 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RE0LD_0LC0LB_1LA0RF_0RA1RB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0LE0RD_0RC0RB_1RA0LF_0LA1LB_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
