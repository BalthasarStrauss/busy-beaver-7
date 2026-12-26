(* CTL7D_1405.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1405) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1405_00 : ~halts (TM_from_str "1RB1LB_1LB0LC_1LD0LF_1RE1LD_1LA0RD_---1LG_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RB0RC_1RD0RF_1LE1RD_1RA0LD_---1RG_1RD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1405_01 : ~halts (TM_from_str "1RB1LB_1LC---_0LF0RD_0LA1RE_1LD0RE_0LG1LD_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC---_0RF0LD_0RA1LE_1RD0LE_0RG1RD_1LA1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1405_02 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RD1LB_---1RE_1RB0RF_0RC0RG_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RA_1LD1RB_---1LE_1LB0LF_0LC0LG_0RA0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1405_03 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LA1LD_0LC---_0RF0RG_0RA0LB_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_1RA1RD_0RC---_0LF0LG_0LA0RB_0RC0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1405_04 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LA1LD_0LC0LF_0RF0RD_0RA0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_1RA1RD_0RC0RF_0LF0LD_0LA0RG_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1405_05 : ~halts (TM_from_str "1RB1LB_1LC1LA_1RD0LB_---1LE_1LB0RF_1RE1RG_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RA_1LD0RB_---1RE_1RB0LF_1LE1LG_0LD1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1405_06 : ~halts (TM_from_str "1RB1LB_1LC1LD_1LA0LC_---1LE_0RF0RA_1RF0RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RD_1RA0RC_---1RE_0LF0LA_1LF0LG_0LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1405_07 : ~halts (TM_from_str "1RB1LB_1LC1LF_1LA1RD_0RC1LE_---0RB_0LG1RA_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RF_1RA1LD_0LC1RE_---0LB_0RG1LA_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1405_08 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LD1LD_0RA0LC_1LE0RF_1RG1RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_0RD1RD_0LA0RC_1RE0LF_1LG1LB_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1405_09 : ~halts (TM_from_str "1RB1LB_1LC1RE_1LF0LD_1RE0LE_0RB0LG_1RA0RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_1RF0RD_1LE0RE_0LB0RG_1LA0LD_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1405_10 : ~halts (TM_from_str "1RB1LB_1LC1RF_0RE1LD_0LC0LG_1RA1RB_0RD0RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LF_0LE1RD_0RC0RG_1LA1LB_0LD0LB_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1405_11 : ~halts (TM_from_str "1RB1LB_1RC0LB_1RD0LC_1RE0RF_1LA0RA_---0RG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RB_1LD0RC_1LE0LF_1RA0LA_---0LG_1RD0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1405_12 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LA0RG_1LE0LA_1RF1LE_0LA0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RD_1RA0LG_1RE0RA_1LF1RE_0RA0LE_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1405_13 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD0RB_1LB1LA_1RA1LF_0LG1RD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_1LD0LB_1RB1RA_1LA1RF_0RG1LD_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1405_14 : ~halts (TM_from_str "1RB1LB_1RC1RE_1LD0RA_1LA1LD_---0RF_0RB0LG_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LE_1RD0LA_1RA1RD_---0LF_0LB0RG_0RF1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1405_15 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LA_1RE1LE_1LA1RF_0RD0RG_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RA_1LE1RE_1RA1LF_0LD0LG_1LF0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1405_16 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LG_0RC0RE_1RF0RF_1LG1RA_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1LD0RG_0LC0LE_1LF0LF_1RG1LA_0RC1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1405_17 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LG_0RF0RE_1RC0RA_1LF0LC_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1LD0RG_0LF0LE_1LC0LA_1RF0RC_0LB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1405_18 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LA0RG_1LB1RE_1RF0LF_0LF0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LD_1RA0LG_1RB1LE_1LF0RF_0RF0LC_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1405_19 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD1LF_1LA0LD_1LA1RE_0LE0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD1RF_1RA0RD_1RA1LE_0RE0RG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1405_20 : ~halts (TM_from_str "1RB1LC_0LA0RG_1RD0LF_1LA0RE_1RC---_1RB0RA_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LG_1LD0RF_1RA0LE_1LC---_1LB0LA_0RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1405_21 : ~halts (TM_from_str "1RB1LC_0LA1LC_0LD1LC_1RE0LE_0RF0LG_1LA1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RC_0RD1RC_1LE0RE_0LF0RG_1RA1LE_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1405_22 : ~halts (TM_from_str "1RB1LC_0LA1LD_1RB1LG_0RF1RE_---1RD_1RA0RG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RD_1LB1RG_0LF1LE_---1LD_1LA0LG_1RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1405_23 : ~halts (TM_from_str "1RB1LC_0LA1LG_1LD1LB_1RE1LB_0LE0RF_1RC0RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RG_1RD1RB_1LE1RB_0RE0LF_1LC0LD_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1405_24 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RF1LE_1LF1RE_---1RG_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LF1RE_1RF1LE_---1LG_1RA1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
