(* CTL7D_3266.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3266) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3266_00 : ~halts (TM_from_str "1RB0RB_0LC1LF_1RD1RC_1RE0RG_1LF0RA_1LD1LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1RF_1LD1LC_1LE0LG_1RF0LA_1RD1RB_---0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3266_01 : ~halts (TM_from_str "1RB0RB_1LA0LC_0LD1LD_1RE1LA_1RF0RG_1LC---_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RA0RC_0RD1RD_1LE1RA_1LF0LG_1RC---_1LE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3266_02 : ~halts (TM_from_str "1RB0RB_1LC0LA_0LA0LD_1RE0LE_0RF0LG_1LA1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RA_0RA0RD_1LE0RE_0LF0RG_1RA1LE_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3266_03 : ~halts (TM_from_str "1RB0RB_1LC0LG_0RD1RA_---1RE_1RF0RC_1LF1LA_0RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RG_0LD1LA_---1LE_1LF0LC_1RF1RA_0LF1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3266_04 : ~halts (TM_from_str "1RB0RB_1LC1LF_0LE0LD_0LB0LC_1RE1RA_1RE0LG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RF_0RE0RD_0RB0RC_1LE1LA_1LE0RG_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3266_05 : ~halts (TM_from_str "1RB0RB_1LC1RC_1LD0RA_1LE1LB_1RD0LF_0LD0LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LC_1RD0LA_1RE1RB_1LD0RF_0RD0RG_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3266_06 : ~halts (TM_from_str "1RB0RB_1LC1RE_---0LD_1RE0LE_1RF1LC_1LG1LA_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_---0RD_1LE0RE_1LF1RC_1RG1RA_1LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3266_07 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LA0LD_1RE0LF_0LB0LA_0RB1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RA0RD_1LE0RF_0RB0RA_0LB1RG_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3266_08 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LD0RD_1RA1LE_0LC0LG_1LB0LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RD0LD_1LA1RE_0RC0RG_1RB0RC_1RD---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3266_09 : ~halts (TM_from_str "1RB0RB_1RC0RE_1LD1RE_1RG0LE_1LD1RF_0LD---_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LE_1RD1LE_1LG0RE_1RD1LF_0RD---_0LA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3266_10 : ~halts (TM_from_str "1RB0RB_1RC0RE_1RD1RF_1LE0RC_1LG0LF_0LD1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LE_1LD1LF_1RE0LC_1RG0RF_0RD1LA_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3266_11 : ~halts (TM_from_str "1RB0RB_1RC1RA_1LD1LG_1LA1LE_1LF0LD_1LD0LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LA_1RD1RG_1RA1RE_1RF0RD_1RD0RC_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3266_12 : ~halts (TM_from_str "1RB0RC_0LA---_1RD1RA_1LE1RC_1RF0LE_1LG0RD_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA---_1LD1LA_1RE1LC_1LF0RE_1RG0LD_0RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3266_13 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD0RC_1LE1RG_1LG0LF_1LE---_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD0LC_1RE1LG_1RG0RF_1RE---_1RB1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3266_14 : ~halts (TM_from_str "1RB0RC_0LC---_1RD1LD_0LE1LD_1RF0LF_0RG1LA_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_1LD1RD_0RE1RD_1LF0RF_0LG1RA_1RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3266_15 : ~halts (TM_from_str "1RB0RC_0LC---_1RE1LD_1LC0LA_0RG1RF_1RD0LA_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_1LE1RD_1RC0RA_0LG1LF_1LD0RA_1LA0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3266_16 : ~halts (TM_from_str "1RB0RC_0LC1RF_1LE0LD_1LC1LG_1RF---_1RA0RB_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LF_1RE0RD_1RC1RG_1LF---_1LA0LB_0RD1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3266_17 : ~halts (TM_from_str "1RB0RC_0LC1RF_1RE1LD_1LC0LA_1RB1RD_0LC1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LF_1LE1RD_1RC0RA_1LB1LD_0RC1LG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3266_18 : ~halts (TM_from_str "1RB0RC_0LC1RG_0RE1LD_0LB0LD_1RF---_0RG1RE_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LG_0LE1RD_0RB0RD_1LF---_0LG1LE_1RA0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3266_19 : ~halts (TM_from_str "1RB0RC_0LC1RG_1RE1LD_1LC0LA_1RF1RD_0LC1RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LG_1LE1RD_1RC0RA_1LF1LD_0RC1LB_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3266_20 : ~halts (TM_from_str "1RB0RC_0RC---_1LD1RG_0LE0LD_1RE1LF_1LD1RA_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_1RD1LG_0RE0RD_1LE1RF_1RD1LA_1RE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3266_21 : ~halts (TM_from_str "1RB0RC_0RC0RA_1LD0LE_1RC0LF_1LC1LA_1LG0LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LA_1RD0RE_1LC0RF_1RC1RA_1RG0RE_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3266_22 : ~halts (TM_from_str "1RB0RC_1LA0LD_---1LD_1LB1LE_0RF0RB_0RG1RE_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RD_---1RD_1RB1RE_0LF0LB_0LG1LE_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3266_23 : ~halts (TM_from_str "1RB0RC_1LA0RF_1RE1LD_0LC0LD_1RA0LD_1RB0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LF_1LE1RD_0RC0RD_1LA0RD_1LB0LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3266_24 : ~halts (TM_from_str "1RB0RC_1LA0RF_1RE1LD_0LC0LD_1RA0LD_1RB1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LF_1LE1RD_0RC0RD_1LA0RD_1LB1LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
