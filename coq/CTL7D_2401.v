(* CTL7D_2401.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2401) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2401_00 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RF1RD_1LA0LE_1RC1LD_0RA1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LD_1LF1LD_1RA0RE_1LC1RD_0LA1LG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2401_01 : ~halts (TM_from_str "1RB0LD_0LC0RE_---1LD_1RE1LF_1RB1RD_0LG0LA_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LE_---1RD_1LE1RF_1LB1LD_0RG0RA_0RE1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2401_02 : ~halts (TM_from_str "1RB0LD_0LC1LB_1RD0LD_0RE0LF_1LA0RB_1LG0RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1RB_1LD0RD_0LE0RF_1RA0LB_1RG0LF_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2401_03 : ~halts (TM_from_str "1RB0LD_0LC1RE_0RA1LD_1LA1LF_0RB1RC_0RA1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LE_0LA1RD_1RA1RF_0LB1LC_0LA1RG_0RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2401_04 : ~halts (TM_from_str "1RB0LD_0RC0LB_1RD1RE_1LB1LD_0RF0LC_---1RG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RB_1LD1LE_1RB1RD_0LF0RC_---1LG_1LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2401_05 : ~halts (TM_from_str "1RB0LD_0RC0RA_1RD1LF_1LE0RB_0LB0LF_1LA0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LA_1LD1RF_1RE0LB_0RB0RF_1RA0RG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2401_06 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD0RA_1LE1LG_0LF1LC_1LA0LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD0LA_1RE1RG_0RF1RC_1RA0RB_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2401_07 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD---_1LA1RF_1RB0RF_0LG0LD_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD---_1RA1LF_1LB0LF_0RG0RD_0RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2401_08 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD0RF_1LA1RG_0RF0LA_1RG1LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD0LF_1RA1LG_0LF0RA_1LG1RA_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2401_09 : ~halts (TM_from_str "1RB0LD_0RC1LB_1LD1RE_1LA0LA_0RG0RF_1RB0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RB_1RD1LE_1RA0RA_0LG0LF_1LB0RA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2401_10 : ~halts (TM_from_str "1RB0LD_0RC1RA_1LD---_1RE0RE_0RF1LE_1LA0LG_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LA_1RD---_1LE0LE_0LF1RE_1RA0RG_1RF1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2401_11 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD---_1LA0LA_0LF0RG_0RA0RE_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD---_1RA0RA_0RF0LG_0LA0LE_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2401_12 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD---_1LA0LA_0LF0RG_1RB0RF_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD---_1RA0RA_0RF0LG_1LB0LF_0RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2401_13 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD---_1LA0LA_1LE0RF_1LD0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD---_1RA0RA_1RE0LF_1RD0RG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2401_14 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD---_1LA0LG_1LE0RF_0LB1RB_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD---_1RA0RG_1RE0LF_0RB1LB_1LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2401_15 : ~halts (TM_from_str "1RB0LD_0RC1RE_1RD1RB_1LA1LD_0LC1RF_0RG1RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1LD1LB_1RA1RD_0RC1LF_0LG1LB_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2401_16 : ~halts (TM_from_str "1RB0LD_0RC1RE_1RD1RG_1LA1LG_0RF---_0LF0RC_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1LD1LG_1RA1RG_0LF---_0RF0LC_0LA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2401_17 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LC1RD_1RE0LA_1RB0LC_0RA1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_1RC1LD_1LE0RA_1LB0RC_0LA1LG_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2401_18 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD---_1RE1LD_0RB0RF_0LF1LA_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_1RD---_1LE1RD_0LB0LF_0RF1RA_1RF0LD") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2401_19 : ~halts (TM_from_str "1RB0LD_1LC---_1LA1RC_1RF1RE_0RC1LF_1LE0LG_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_1RA1LC_1LF1LE_0LC1RF_1RE0RG_1RF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2401_20 : ~halts (TM_from_str "1RB0LD_1LC0RA_1RF0LD_1LE1RG_0LB0LB_1RD1RC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_1LF0RD_1RE1LG_0RB0RB_1LD1LC_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2401_21 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RE1LD_1LA1LG_1LG0LF_1RG---_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LB_0LE1RD_1RA1RG_1RG0RF_1LG---_0LA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2401_22 : ~halts (TM_from_str "1RB0LD_1RC0LA_1RD0RA_1LB0LE_1LF0RC_1LB0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1LD0LA_1RB0RE_1RF0LC_1RB0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2401_23 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_1LA0LE_1LD0LD_1RG---_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LF_1RA0RE_1RD0RD_1LG---_0LD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2401_24 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RE_1LA0LA_1RF1RG_0RC1LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0LE_1RA0RA_1LF1LG_0LC1RB_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
