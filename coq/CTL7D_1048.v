(* CTL7D_1048.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1048) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1048_00 : ~halts (TM_from_str "1RB1LD_1RC0LG_1LA1RF_0LF0LE_1LF0LG_0RB0LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_1RA1LF_0RF0RE_1RF0RG_0LB0RA_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1048_01 : ~halts (TM_from_str "1RB1LD_1RC0LG_1LD0RE_0RB0LC_1RF---_0RB0RD_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_1RD0LE_0LB0RC_1LF---_0LB0LD_1RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1048_02 : ~halts (TM_from_str "1RB1LD_1RC0LG_1RD---_1LE0RG_0RF0LF_1RA1RD_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_1LD---_1RE0LG_0LF0RF_1LA1LD_1LE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1048_03 : ~halts (TM_from_str "1RB1LD_1RC0LG_1RD---_1RE0LF_1LA0RA_0LB0LD_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_1LD---_1LE0RF_1RA0LA_0RB0RD_0RC0LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1048_04 : ~halts (TM_from_str "1RB1LD_1RC0LG_1RD0RB_0RE0LA_1RF1LG_1LB---_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_1LD0LB_0LE0RA_1LF1RG_1RB---_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1048_05 : ~halts (TM_from_str "1RB1LD_1RC0LG_1RD0RB_1RE0LG_1RF0RA_1LA---_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_1LD0LB_1LE0RG_1LF0LA_1RA---_1RB0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1048_06 : ~halts (TM_from_str "1RB1LD_1RC0LG_1RD0RF_0LE0LD_0RA1LA_1RF1RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_1LD0LF_0RE0RD_0LA1RA_1LF1LB_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1048_07 : ~halts (TM_from_str "1RB1LD_1RC0LG_1RD1RA_1RE0RC_0RF0RA_1LA---_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_1LD1LA_1LE0LC_0LF0LA_1RA---_0RC1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1048_08 : ~halts (TM_from_str "1RB1LD_1RC0LG_1RD1RA_1RE0RC_1RF0RA_0LG---_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_1LD1LA_1LE0LC_1LF0LA_0RG---_0RC1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1048_09 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LA0RA_0RB0LE_0LF---_0LD0LG_0LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_0RA0LA_0LB0RE_0RF---_0RD0RG_0RB1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1048_10 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LA0RD_1RG1LE_1RF1LF_0LA0LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_0RA0LD_1LG1RE_1LF1RF_0RA0RE_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1048_11 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LA1RG_0RB0LE_0LF---_0LD0LG_0LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_0RA1LG_0LB0RE_0RF---_0RD0RG_0RB1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1048_12 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LD---_0LE0RE_1RF0LF_1RG1LB_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_0RD---_0RE0LE_1LF0RF_1LG1RB_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1048_13 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LD1RB_0LF1LE_---1LF_1LG0RC_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_0RD1LB_0RF1RE_---1RF_1RG0LC_0RA0LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1048_14 : ~halts (TM_from_str "1RB1LD_1RC0RA_0RD0RD_0LE0LC_1LA1LF_1LG---_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_0LD0LD_0RE0RC_1RA1RF_1RG---_0LC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1048_15 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA---_1RB0LE_1LD0LF_0LG0LE_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA---_1LB0RE_1RD0RF_0RG0RE_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1048_16 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA0LG_1RB0LE_1LD1LF_0LG0LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA0RG_1LB0RE_1RD1RF_0RG0RD_---0RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1048_17 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA0RD_0RF0LE_1LD1LD_0RG0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA0LD_0LF0RE_1RD1RD_0LG0RC_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1048_18 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA0RE_0LA0LB_1RF0LB_---1RG_1LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA0LE_0RA0RB_1LF0RB_---1LG_1RG1LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1048_19 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA0RE_1LE1LD_1LF0LD_0RG0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA0LE_1RE1RD_1RF0RD_0LG0RB_---1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1048_20 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA0RG_1RB0LE_0RF0LC_0LB---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA0LG_1LB0RE_0LF0RC_0RB---_0RA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1048_21 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA0RG_1RB0LE_1RF0LC_1LA---_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA0LG_1LB0RE_1LF0RC_1RA---_0RD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1048_22 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RB_0LA0LE_0LF0LC_1LA1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LB_0RA0RE_0RF0RC_1RA1RG_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1048_23 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RB_1RF0LE_0LF0LC_0RA1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LB_1LF0RE_0RF0RC_0LA1RG_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1048_24 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RB_1RF0LE_0LF0LC_1LA1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LB_1LF0RE_0RF0RC_1RA1RG_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
