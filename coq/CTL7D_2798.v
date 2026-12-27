(* CTL7D_2798.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2798) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2798_00 : ~halts (TM_from_str "1RB1LG_1LC0LE_1RD0LB_1RE0RD_1RB0LF_0LA0RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_1LD0RB_1LE0LD_1LB0RF_0RA0LC_0RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2798_01 : ~halts (TM_from_str "1RB1LG_1LC0LF_0LE0LD_0LE0RF_1RA0LA_1LB0RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_0RE0RD_0RE0LF_1LA0RA_1RB0LE_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2798_02 : ~halts (TM_from_str "1RB1LG_1LC0LG_1LD0RD_1RE0LB_0LA0RF_1RC1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RG_1RD0LD_1LE0RB_0RA0LF_1LC1LG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2798_03 : ~halts (TM_from_str "1RB1LG_1LC0RA_1RE1LD_0LB---_1LF1LE_0LG0LF_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1LE1RD_0RB---_1RF1RE_0RG0RF_1LG0LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2798_04 : ~halts (TM_from_str "1RB1LG_1LC0RC_1LD1RD_1RB1LE_0LF1LD_1RA0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1RD1LD_1LB1RE_0RF1RD_1LA0RA_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2798_05 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE1LD_1LC0RA_0LA0RF_1LE0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LE1RD_1RC0LA_0RA0LF_1RE0LB_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2798_06 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LE0LD_0RB0LF_0LF1RC_1LA1LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_1RE0RD_0LB0RF_0RF1LC_1RA1RB_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2798_07 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RC1LD_1LC1LE_1LA0LC_0RD1RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1LC1RD_1RC1RE_1RA0RC_0LD1LB_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2798_08 : ~halts (TM_from_str "1RB1LG_1LC1LF_1LD0LB_0RE---_0RA1RF_1RB1RG_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RF_1RD0RB_0LE---_0LA1LF_1LB1LG_1RB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2798_09 : ~halts (TM_from_str "1RB1LG_1LC1RD_0LD1LC_1RA0LE_1LC0LF_1LG0RB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_0RD1RC_1LA0RE_1RC0RF_1RG0LB_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2798_10 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LD0LC_1RD1LB_---1LF_1LC1RG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_0RD0RC_1LD1RB_---1RF_1RC1LG_1LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2798_11 : ~halts (TM_from_str "1RB1LG_1LC1RF_---0LD_1LE1LC_1RB1LA_0RE0RG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_---0RD_1RE1RC_1LB1RA_0LE0LG_1RD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2798_12 : ~halts (TM_from_str "1RB1LG_1LC1RG_1RD1LB_0RF0RE_1LC0LC_1RA1RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LG_1LD1RB_0LF0LE_1RC0RC_1LA1LD_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2798_13 : ~halts (TM_from_str "1RB1LG_1RC0LE_1LD0LC_0RB0LD_1RE1RF_0RA---_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_1RD0RC_0LB0RD_1LE1LF_0LA---_0RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2798_14 : ~halts (TM_from_str "1RB1LG_1RC0LE_1LD1LF_0LE1LE_1RF0LD_0RG0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_1RD1RF_0RE1RE_1LF0RD_0LG0LA_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2798_15 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0RA_1LE1RD_1RD1LF_0LA0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1RD0LA_1RE1LD_1LD1RF_0RA0RE_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2798_16 : ~halts (TM_from_str "1RB1LG_1RC1LA_1LD1RE_1RF0RC_1LE1RD_---1LB_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_1RD1LE_1LF0LC_1RE1LD_---1RB_0RA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2798_17 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD1LF_0LE1LD_1LA0LB_1LC0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD1RF_0RE1RD_1RA0RB_1RC0LB_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2798_18 : ~halts (TM_from_str "1RB1RA_0LC0LA_---1LD_1RE1LG_1RF0RD_0LD1RE_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RA_---1RD_1LE1RG_1LF0LD_0RD1LE_0RD0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2798_19 : ~halts (TM_from_str "1RB1RA_0RC---_1LD0LA_1RE0LD_0RC1RF_0RG1RC_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC---_1RD0RA_1LE0RD_0LC1LF_0LG1LC_0RC0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2798_20 : ~halts (TM_from_str "1RB1RA_0RC0LE_1LD0RF_1LE1LB_1RA0LB_1RG1LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RE_1RD0LF_1RE1RB_1LA0RB_1LG1RE_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2798_21 : ~halts (TM_from_str "1RB1RA_0RC0LE_1RD---_1RE0RA_1RF1LE_0LF1LG_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RE_1LD---_1LE0LA_1LF1RE_0RF1RG_0LC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2798_22 : ~halts (TM_from_str "1RB1RA_0RC0RE_1LD0RB_1LE1LF_0LA1LD_0RA0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LE_1RD0LB_1RE1RF_0RA1RD_0LA0RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2798_23 : ~halts (TM_from_str "1RB1RA_1LB0RC_0LD1RD_0RE0LA_1LF---_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB0LC_0RD1LD_0LE0RA_1RF---_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2798_24 : ~halts (TM_from_str "1RB1RA_1LC0LE_1LD0RC_1LE---_1LF1LE_1RA0LG_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_1RD0LC_1RE---_1RF1RE_1LA0RG_1RD1RF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
