(* CTL7D_2299.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2299) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2299_00 : ~halts (TM_from_str "1RB1LD_0LC0RG_0RA0RD_1RE0RF_1LF1RE_1LA0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LG_0LA0LD_1LE0LF_1RF1LE_1RA0RF_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2299_01 : ~halts (TM_from_str "1RB1LD_0LC1RE_1RF0RD_1LA0LF_0RC1RG_1LA1LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_1LF0LD_1RA0RF_0LC1LG_1RA1RA_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2299_02 : ~halts (TM_from_str "1RB1LD_0RC0RE_0LD0RF_1LA0RF_0LA1RB_1RG0LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_0RD0LF_1RA0LF_0RA1LB_1LG0RE_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2299_03 : ~halts (TM_from_str "1RB1LD_0RC1RB_0RD1LD_1LE1LA_0LF1LG_1RE1LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_0LD1RD_1RE1RA_0RF1RG_1LE1RC_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2299_04 : ~halts (TM_from_str "1RB1LD_0RC1RD_1LA0LE_1LC1RF_0RA1LE_0RG1RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LD_1RA0RE_1RC1LF_0LA1RE_0LG1LB_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2299_05 : ~halts (TM_from_str "1RB1LD_0RC1RF_1RD1LE_1LE0RA_1LA0LA_---0RG_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_1LD1RE_1RE0LA_1RA0RA_---0LG_1LC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2299_06 : ~halts (TM_from_str "1RB1LD_0RC1RF_1RD1RG_1RE0LD_1LA0RA_0RB0RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_1LD1LG_1LE0RD_1RA0LA_0LB0LD_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2299_07 : ~halts (TM_from_str "1RB1LD_1LC---_0LE0LD_1RC0LA_1RG1RF_1RE0RD_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_0RE0RD_1LC0RA_1LG1LF_1LE0LD_0RC0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2299_08 : ~halts (TM_from_str "1RB1LD_1LC0RD_0LA1RB_1LE0LG_0LF0LE_1RF1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LD_0RA1LB_1RE0RG_0RF0RE_1LF1RC_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2299_09 : ~halts (TM_from_str "1RB1LD_1LC0RE_---0LD_1RA1LF_0LB0RG_1LA1LB_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_---0RD_1LA1RF_0RB0LG_1RA1RB_0LA0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2299_10 : ~halts (TM_from_str "1RB1LD_1LC0RE_0RA0LD_1RA1LF_0LB0RC_1LA1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_0LA0RD_1LA1RF_0RB0LC_1RA1RG_1RC---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2299_11 : ~halts (TM_from_str "1RB1LD_1LC1LA_---0RA_0LE1RB_1RF0LF_0RG1LC_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RA_---0LA_0RE1LB_1LF0RF_0LG1RC_1RA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2299_12 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_1RF0LC_0LF0LG_1RF0RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1RE1RA_1LF0RC_0RF0RG_1LF0LA_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2299_13 : ~halts (TM_from_str "1RB1LD_1LC1RE_---0RA_1RE1LA_1RF0LD_1LE1RG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_---0LA_1LE1RA_1LF0RD_1RE1LG_0LC0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2299_14 : ~halts (TM_from_str "1RB1LD_1LC1RE_0RD1RD_1LA0LA_0RG1RF_0RB1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_0LD1LD_1RA0RA_0LG1LF_0LB1LF_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2299_15 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LE1RA_0LA1LB_1RC1LD_0RC0RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1RE1LA_0RA1RB_1LC1RD_0LC0LG_---1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2299_16 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LF0RD_1RB1LE_0LC0LA_1LA0LG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1RF0LD_1LB1RE_0RC0RA_1RA0RG_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2299_17 : ~halts (TM_from_str "1RB1LD_1RC---_0RD0RA_1RE0RG_1LF1LE_1LC0LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0LD0LA_1LE0LG_1RF1RE_1RC0RF_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2299_18 : ~halts (TM_from_str "1RB1LD_1RC---_1LA0RE_0RD0LA_0LE0RF_1RG1LD_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RA0LE_0LD0RA_0RE0LF_1LG1RD_1LA1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2299_19 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LD1LC_1RB1RE_0LB1LF_---0LG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RD1RC_1LB1LE_0RB1RF_---0RG_1RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2299_20 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LA0RF_0LA1LE_0RC1LA_1RG1LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1RA0LF_0RA1RE_0LC1RA_1LG1RD_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2299_21 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LD1RA_0LB0LE_1RA0LF_1LG0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1RD1LA_0RB0RE_1LA0RF_1RG0RD_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2299_22 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA---_1RA0LE_1RA1LA_1LC1RG_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA---_1LA0RE_1LA1RA_1RC1LG_0LE1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2299_23 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RD_1RG0LE_1RA0LD_0LD1RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0LD_1LG0RE_1LA0RD_0RD1LE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2299_24 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LE1RB_1RG0LF_1LA0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RE1LB_1LG0RF_1RA0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
