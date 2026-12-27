(* CTL7D_3687.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3687) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3687_00 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RD1LC_1RE0LB_---0RF_1RA0RB_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RB_1LD1RC_1LE0RB_---0LF_1LA0LB_1RD1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3687_01 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RC_1LE0RF_0LA0LD_0LB1RA_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1RD1LC_1RE0LF_0RA0RD_0RB1LA_0RD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3687_02 : ~halts (TM_from_str "1RB1RG_0RC---_1RD1RC_1LE1RF_1LB1LD_0LC0RA_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1LD1LC_1RE1LF_1RB1RD_0RC0LA_0RE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3687_03 : ~halts (TM_from_str "1RB1RG_0RC0LD_1RD0LE_1LE0RF_1LC0LC_1RA1RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RD_1LD0RE_1RE0LF_1RC0RC_1LA1LE_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3687_04 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LC0RD_---1RE_1RG1LF_1LE0LF_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RE_1RC0LD_---1LE_1LG1RF_1RE0RF_1LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3687_05 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD0RA_1LB1RE_1RE0LF_---1LC_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD0LA_1RB1LE_1LE0RF_---1RC_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3687_06 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD---_1LE1LE_1RB0LF_1LE0LE_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD---_1RE1RE_1LB0RF_1RE0RE_0RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3687_07 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD0LA_1LE---_1LF1LC_0LG0LF_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD0RA_1RE---_1RF1RC_0RG0RF_0LB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3687_08 : ~halts (TM_from_str "1RB1RG_0RC0RC_1LD1LE_0LE0RE_1RF0LC_0RB1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LC_1RD1RE_0RE0LE_1LF0RC_0LB1LA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3687_09 : ~halts (TM_from_str "1RB1RG_0RC0RD_1LA0RD_1LE0RE_0LF0RG_1RA0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LD_1RA0LD_1RE0LE_0RF0LG_1LA0RA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3687_10 : ~halts (TM_from_str "1RB1RG_0RC0RD_1LA1RC_1RE1LF_1LD---_0LF0LA_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LD_1RA1LC_1LE1RF_1RD---_0RF0RA_1RF0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3687_11 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD0RD_0LE0LD_1RF0LF_1RA0LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1RD0LD_0RE0RD_1LF0RF_1LA0RE_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3687_12 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LA0LA_1LE0LC_1RB0LF_1RA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LD_1RA0RA_1RE0RC_1LB0RF_1LA0RE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3687_13 : ~halts (TM_from_str "1RB1RG_0RC1RD_1RD0LF_1RE0RC_1LF0RA_1LC0LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LD_1LD0RF_1LE0LC_1RF0LA_1RC0RC_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3687_14 : ~halts (TM_from_str "1RB1RG_0RC1RF_0RD0LA_1RE0LF_1LF0LE_0RA1LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LF_0LD0RA_1LE0RF_1RF0RE_0LA1RD_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3687_15 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD0RA_0LE0RE_0LF0LC_1RG0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LF_1RD0LA_0RE0LE_0RF0RC_1LG0RB_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3687_16 : ~halts (TM_from_str "1RB1RG_1LC---_0LE1RD_1LE0RB_1RF0LD_1RA0RE_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_0RE1LD_1RE0LB_1LF0RD_1LA0LE_0LC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3687_17 : ~halts (TM_from_str "1RB1RG_1LC---_1RE1LD_1LC0LC_1RC0LF_0RA1RF_0RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LE1RD_1RC0RC_1LC0RF_0LA1LF_0LE1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3687_18 : ~halts (TM_from_str "1RB1RG_1LC0LE_0RA1RD_1LF0LB_1RF1LE_1LD0RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_0LA1LD_1RF0RB_1LF1RE_1RD0LC_1LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3687_19 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LA1LD_1RE0LC_1RF0RB_0LD---_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0RA1RD_1LE0RC_1LF0LB_0RD---_1LA1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3687_20 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RB0LD_1RA0LC_1RF1LC_0RD1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LB0RD_1LA0RC_1LF1RC_0LD1LA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3687_21 : ~halts (TM_from_str "1RB1RG_1LC0RF_---1LD_1LE0LC_1LA0LE_0RC1RG_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_---1RD_1RE0RC_1RA0RE_0LC1LG_1LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3687_22 : ~halts (TM_from_str "1RB1RG_1LC1LA_1RF0RD_1LD0LE_1LB1LC_---1RC_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RA_1LF0LD_1RD0RE_1RB1RC_---1LC_1LC0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3687_23 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RE0LD_0LC0LF_1RA1RE_0RB1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LE0RD_0RC0RF_1LA1LE_0LB1RD_0LC---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3687_24 : ~halts (TM_from_str "1RB1RG_1LC1LE_---1RD_1RE1RD_1LF1LB_1LG0LF_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_---1LD_1LE1LD_1RF1RB_1RG0RF_0LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
