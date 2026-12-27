(* CTL7D_2748.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2748) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2748_00 : ~halts (TM_from_str "1RB0RD_1LB0LC_1RD---_1LE1LD_1RG0LF_1LD0LE_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RB0RC_1LD---_1RE1RD_1LG0RF_1RD0RE_1RE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2748_01 : ~halts (TM_from_str "1RB0RD_1LC0LG_0LD0LB_1RE0LE_1RA0RF_0LB---_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RG_0RD0RB_1LE0RE_1LA0LF_0RB---_0RC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2748_02 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RD0RD_0LE1LD_1RF0LF_0RB1LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RG_1LD0LD_0RE1RD_1LF0RF_0LB1RA_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2748_03 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LB_1RA0LC_1RF---_0RG0RC_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RB_1LA0RC_1LF---_0LG0LC_0LA0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2748_04 : ~halts (TM_from_str "1RB0RD_1LC0RG_1LD1LB_0RE0LC_0RC1RF_1RA0RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_1RD1RB_0LE0RC_0LC1LF_1LA0LE_---0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2748_05 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RD1RC_0LE1LD_1RF0LF_0RB1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_1LD1LC_0RE1RD_1LF0RF_0LB1RA_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2748_06 : ~halts (TM_from_str "1RB0RD_1LC1RE_0LD0LC_1LA0LB_0RA1RF_1RG1RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_0RD0RC_1RA0RB_0LA1LF_1LG1LE_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2748_07 : ~halts (TM_from_str "1RB0RD_1RC0LE_0LA1RF_0RE0RG_1LE0LC_0RA0LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RE_0RA1LF_0LE0LG_1RE0RC_0LA0RE_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2748_08 : ~halts (TM_from_str "1RB0RD_1RC0LE_0RD1RD_1LB0RG_1RF0LB_0RA1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RE_0LD1LD_1RB0LG_1LF0RB_0LA1LA_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2748_09 : ~halts (TM_from_str "1RB0RD_1RC0LE_1LC0RD_1RA0LE_1LD0LF_1LG1LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RE_1RC0LD_1LA0RE_1RD0RF_1RG1RE_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2748_10 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LD0LA_1RA0LE_1LD0LF_1LE0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LB_1RD0RA_1LA0RE_1RD0RF_1RE0LG_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2748_11 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LD1RA_1RA0LE_1LD0LD_0RG---_0LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LF_1RD1LA_1LA0RE_1RD0RD_0LG---_0RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2748_12 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LD0RB_1LB0RE_---1LC_1RA0LG_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_1RD0LB_1RB0LE_---1RC_1LA0RG_0RB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2748_13 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LD1RG_1LE0LE_1RF0LD_1RA0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_1RD1LG_1RE0RE_1LF0RD_1LA0LE_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2748_14 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LD0RF_1RA0LE_1LD0LD_1LA---_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_1RD0LF_1LA0RE_1RD0RD_1RA---_1LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2748_15 : ~halts (TM_from_str "1RB0RE_0LC---_0LD1LC_1RE0LG_0LF1LC_1LD1RG_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC---_0RD1RC_1LE0RG_0RF1RC_1RD1LG_0LF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2748_16 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1LC_1LE0LA_1RB0RG_---1RA_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1RC_1RE0RA_1LB0LG_---1LA_0LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2748_17 : ~halts (TM_from_str "1RB0RE_0LC0RG_0RE1LD_1LE1RB_0LF0LD_1LA0RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LG_0LE1RD_1RE1LB_0RF0RD_1RA0LC_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2748_18 : ~halts (TM_from_str "1RB0RE_0LC0RG_1LF1RD_0LE---_0RA1RC_1RA0LB_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LG_1RF1LD_0RE---_0LA1LC_1LA0RB_0LF0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2748_19 : ~halts (TM_from_str "1RB0RE_0LC1RA_1LD1LC_0LE1LE_1LF1LD_0RG0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LA_1RD1RC_0RE1RE_1RF1RD_0LG0RB_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2748_20 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD1RB_0LE0LD_0RF0LC_1RF0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_1RD1LB_0RE0RD_0LF0RC_1LF0LG_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2748_21 : ~halts (TM_from_str "1RB0RE_0RC0RF_1RD1LE_1LE0LF_1RA0LD_1LG1LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1LD1RE_1RE0RF_1LA0RD_1RG1RD_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2748_22 : ~halts (TM_from_str "1RB0RE_0RC1LE_1RD0RE_1LB1LE_1LF0LA_1LC0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RE_1LD0LE_1RB1RE_1RF0RA_1RC0RG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2748_23 : ~halts (TM_from_str "1RB0RE_1LB0RC_1RE0LD_1LC1LF_1LG1RA_1LD0RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB0LC_1LE0RD_1RC1RF_1RG1LA_1RD0LD_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2748_24 : ~halts (TM_from_str "1RB0RE_1LC---_0LG1LD_1RA0LC_0LA1RF_1RA1LC_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_0RG1RD_1LA0RC_0RA1LF_1LA1RC_0LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
