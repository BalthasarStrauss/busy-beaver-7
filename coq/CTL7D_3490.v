(* CTL7D_3490.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3490) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3490_00 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RF0LD_1RE0LC_1LD---_0RA0RG_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_1LF0RD_1LE0RC_1RD---_0LA0LG_0RE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3490_01 : ~halts (TM_from_str "1RB1RF_1LC0RG_---0LD_1RE0LE_1RF1LB_1LG0LB_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_---0RD_1LE0RE_1LF1RB_1RG0RB_1LE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3490_02 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RD0LB_1RA0RC_1LB0LC_1RC1RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1LD0RB_1LA0LC_1RB0RC_1LC1LG_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3490_03 : ~halts (TM_from_str "1RB1RF_1LC1LF_1LD0LB_0RE0LG_1LB0RA_0RD1LB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RF_1RD0RB_0LE0RG_1RB0LA_0LD1RB_1LD---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3490_04 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_0RA1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_0LA1LG_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3490_05 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_0RA1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_0LA1LG_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3490_06 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_1LA1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_1RA1LG_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3490_07 : ~halts (TM_from_str "1RB1RF_1RC0LB_1LD0RD_1RE1LB_1RA0RC_---1LG_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_1RD0LD_1LE1RB_1LA0LC_---1RG_1LB1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3490_08 : ~halts (TM_from_str "1RB1RF_1RC0LF_1RD1RG_0RE0RA_1LF0RA_0LB0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RF_1LD1LG_0LE0LA_1RF0LA_0RB0RA_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3490_09 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD---_0LE1LD_1LF1LD_1LG0LB_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD---_0RE1RD_1RF1RD_1RG0RB_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3490_10 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0RC_0LB0LE_1RB0LD_1RG---_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD0LC_0RB0RE_1LB0RD_1LG---_0RE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3490_11 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD1LA_0RB1RE_1LE0LC_---0RE_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD1RA_0LB1LE_1RE0RC_---0LE_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3490_12 : ~halts (TM_from_str "1RB1RG_0LC---_1LE0RD_0RC0LF_1LF0LF_1RA0LE_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_1RE0LD_0LC0RF_1RF0RF_1LA0RE_1RF0LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3490_13 : ~halts (TM_from_str "1RB1RG_0LC0RA_1RB1LD_1LE0LC_0RE0LF_1LC---_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LA_1LB1RD_1RE0RC_0LE0RF_1RC---_0LB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3490_14 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD0RF_1LE0LD_1RC0LE_1LE1RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD0LF_1RE0RD_1LC0RE_1RE1LA_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3490_15 : ~halts (TM_from_str "1RB1RG_0RC0RD_1LD1RF_1LE0LA_1LB0LD_0RG0RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LD_1RD1LF_1RE0RA_1RB0RD_0LG0LD_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3490_16 : ~halts (TM_from_str "1RB1RG_0RC1RA_1RD1RB_1RE0RD_1RF0LC_0LA0LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LA_1LD1LB_1LE0LD_1LF0RC_0RA0RF_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3490_17 : ~halts (TM_from_str "1RB1RG_1LC---_1RE0LD_0LC1LG_0RC1LF_0RA0RA_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LE0RD_0RC1RG_0LC1RF_0LA0LA_1RD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3490_18 : ~halts (TM_from_str "1RB1RG_1LC0LB_1RD0LB_0RE0RC_0RF0LG_1RA---_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_1LD0RB_0LE0LC_0LF0RG_1LA---_1LF0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3490_19 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LG1LD_0LE---_0LF1RG_1RC1LD_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0RG1RD_0RE---_0RF1LG_1LC1RD_1RA0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3490_20 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LD1RD_0RA1LE_0LC1LF_1LA---_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_0RD1LD_0LA1RE_0RC1RF_1RA---_1RD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3490_21 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LA0LD_1LE1LC_0RB0LB_1RA---_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0RA0RD_1RE1RC_0LB0RB_1LA---_1RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3490_22 : ~halts (TM_from_str "1RB1RG_1LC1RA_1LD0LC_1LE1LD_1LF0RB_1RG---_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1RD0RC_1RE1RD_1RF0LB_1LG---_1RE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3490_23 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LD0LC_1RE0LB_0RB1RF_0RD0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1RD0RC_1LE0RB_0LB1LF_0LD0LA_0RB---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3490_24 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RG_1RA1RE_0LF1LE_1RB0LC_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD0LG_1LA1LE_0RF1RE_1LB0RC_1LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
