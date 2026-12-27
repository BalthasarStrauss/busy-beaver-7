(* CTL7D_3426.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3426) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3426_00 : ~halts (TM_from_str "1RB0LA_0RC1RB_0LD1RD_1LE0RG_1RF0LC_---0RA_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LB_0RD1LD_1RE0LG_1LF0RC_---0LA_1RD0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3426_01 : ~halts (TM_from_str "1RB0LA_0RC1RB_0RD0RF_1LE0LF_0LF---_1LA1RG_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LB_0LD0LF_1RE0RF_0RF---_1RA1LG_1LF0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3426_02 : ~halts (TM_from_str "1RB0LA_1LC---_0RD1RC_1RE1RA_0LF0LE_0LG1LF_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC---_0LD1LC_1LE1LA_0RF0RE_0RG1RF_0LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3426_03 : ~halts (TM_from_str "1RB0LA_1LC---_1LE0RD_0LD1RE_1LF0LG_0RA1LC_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC---_1RE0LD_0RD1LE_1RF0RG_0LA1RC_0RC1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3426_04 : ~halts (TM_from_str "1RB0LA_1LC---_1RA1LD_0RE0LG_1LB1RF_0RD0RE_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC---_1LA1RD_0LE0RG_1RB1LF_0LD0LE_1LC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3426_05 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RE0LD_1RC---_0RE1RF_1LB0RE_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1LE0RD_1LC---_0LE1LF_1RB0LE_0RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3426_06 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RD0LD_1RA1LG_0RF---_1RC0LD_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0LD0RD_1LA1RG_0LF---_1LC0RD_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3426_07 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0LD_0LC0LG_0RF1RA_1LA1RF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RA0RD_0RC0RG_0LF1LA_1RA1LF_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3426_08 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0LD_0LC1LA_0RF1RG_1LA1RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RA0RD_0RC1RA_0LF1LG_1RA1LF_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3426_09 : ~halts (TM_from_str "1RB0LA_1LC0RF_---1LD_0LE0LA_0RA0LB_1RB1RG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_---1RD_0RE0RA_0LA0RB_1LB1LG_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3426_10 : ~halts (TM_from_str "1RB0LA_1LC0RF_0LG1LD_1RE0LC_0LF1LE_1RA0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_0RG1RD_1LE0RC_0RF1RE_1LA0LE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3426_11 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RB1LD_0LE0LF_1RA0RG_1RC1RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_1LB1RD_0RE0RF_1LA0LG_1LC1LE_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3426_12 : ~halts (TM_from_str "1RB0LA_1LC1LD_0RD0LD_1LA1RE_0LG0RF_0RB1RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RD_0LD0RD_1RA1LE_0RG0LF_0LB1LD_---1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3426_13 : ~halts (TM_from_str "1RB0LA_1LC1RA_1RD1LB_1RG0RE_0RF1RD_1LF1RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LA_1LD1RB_1LG0LE_0LF1LD_1RF1LE_1LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3426_14 : ~halts (TM_from_str "1RB0LA_1LC1RD_---1LD_1RE0LF_1RA0RB_0LA0LG_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_---1RD_1LE0RF_1LA0LB_0RA0RG_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3426_15 : ~halts (TM_from_str "1RB0LA_1RC0LA_1RD1RC_0RE1RF_0LF0RB_1LB1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RA_1LD1LC_0LE1LF_0RF0LB_1RB1LG_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3426_16 : ~halts (TM_from_str "1RB0LA_1RC0RA_0LD0RC_1LE1LD_0RF0LC_1RG1RF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_0RD0LC_1RE1RD_0LF0RC_1LG1LF_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3426_17 : ~halts (TM_from_str "1RB0LA_1RC1RF_1LD0RA_---0LE_1RG0LF_1LE1LC_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LF_1RD0LA_---0RE_1LG0RF_1RE1RC_1RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3426_18 : ~halts (TM_from_str "1RB0LA_1RC1RG_0LD0RD_0RE1RD_0RF1RB_1LF0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_0RD0LD_0LE1LD_0LF1LB_1RF0RA_---1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3426_19 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD1RA_1LE0LD_0LF0LE_1RF0RC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD1LA_1RE0RD_0RF0RE_1LF0LC_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3426_20 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD0RB_1LE---_1LF0LF_1RF1LC_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD0LB_1RE---_1RF0RF_1LF1RC_0RA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3426_21 : ~halts (TM_from_str "1RB0LB_0RC1RD_0LD0RF_1LE0RE_1RA0LE_1RD0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LD_0RD0LF_1RE0LE_1LA0RE_1LD0LG_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3426_22 : ~halts (TM_from_str "1RB0LB_1LC0LD_0RE1LA_0LA1RD_0RG1RF_0RC---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RD_0LE1RA_0RA1LD_0LG1LF_0LC---_1LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3426_23 : ~halts (TM_from_str "1RB0LB_1LC0RA_0LG0LD_1LE1LB_1RF1LE_1LD0RE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LA_0RG0RD_1RE1RB_1LF1RE_1RD0LE_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3426_24 : ~halts (TM_from_str "1RB0LB_1LC0RB_1LD1RC_1RE0LD_0RA0RF_---1RG_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LB_1RD1LC_1LE0RD_0LA0LF_---1LG_1LD1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
