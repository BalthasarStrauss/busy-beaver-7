(* CTL7D_2157.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2157) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2157_00 : ~halts (TM_from_str "1RB1RG_1RC0RA_0RD1LF_1LE1RE_1LC0RB_0LC0LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_0LD1RF_1RE1LE_1RC0LB_0RC0RF_---0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2157_01 : ~halts (TM_from_str "1RB1RG_1RC0RA_0RD1RB_0LE0LF_1LF1LD_1LB0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_0LD1LB_0RE0RF_1RF1RD_1RB0RE_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2157_02 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD---_0LD1LE_1RB0LF_1RD0LE_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD---_0RD1RE_1LB0RF_1LD0RE_0RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2157_03 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD---_1RB1LE_1RB0LF_1LE0LE_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD---_1LB1RE_1LB0RF_1RE0RE_0RG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2157_04 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD---_1RG1LE_1RB0LF_0RC0LE_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD---_1LG1RE_1LB0RF_0LC0RE_0RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2157_05 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0LB_---0LE_1LA1LF_1RF0LG_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0RB_---0RE_1RA1RF_1LF0RG_1RC0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2157_06 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0LC_0RA1LE_1RC0LF_1LE1LB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0RC_0LA1RE_1LC0RF_1RE1RB_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2157_07 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0LC_0RA1LE_1RC0LF_1RF1LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0RC_0LA1RE_1LC0RF_1LF1RE_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2157_08 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0LD_0LE0LC_1RF0RA_1RE---_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0RD_0RE0RC_1LF0LA_1LE---_0LB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2157_09 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0LD_0LE0LC_1RF0RA_1RE---_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0RD_0RE0RC_1LF0LA_1LE---_0LB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2157_10 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0LE_---0LC_0LF0LC_1RF0RA_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0RE_---0RC_0RF0RC_1LF0LA_0LB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2157_11 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0LE_---0LC_0LF0LC_1RF0RA_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0RE_---0RC_0RF0RC_1LF0LA_0LB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2157_12 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0LE_---0LC_0LF0LC_1RF0RA_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0RE_---0RC_0RF0RC_1LF0LA_0LB1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2157_13 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0LE_---0LC_0LF0RB_1LA1LF_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0RE_---0RC_0RF0LB_1RA1RF_0LF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2157_14 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0LE_0RE0LC_0RB1LF_1LE---_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0RE_0LE0RC_0LB1RF_1RE---_0LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2157_15 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0LE_1RC0LC_1LF1RE_0RD0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0RE_1LC0RC_1RF1LE_0LD0LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2157_16 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0LE_1RF1LE_0LD0RC_0RB0RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0RE_1LF1RE_0RD0LC_0LB0LE_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2157_17 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RB_1LA0LE_1LF0LD_0LD0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0LB_1RA0RE_1RF0RD_0RD0RF_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2157_18 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RB_1RE0LD_0RF0LB_0LC1RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0LB_1LE0RD_0LF0RB_0RC1LD_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2157_19 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RB_1RE0LD_0RF0LB_0LC1RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0LB_1LE0RD_0LF0RB_0RC1LD_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2157_20 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RC_1LE0LC_0RE0LF_1LG---_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0LC_1RE0RC_0LE0RF_1RG---_1LB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2157_21 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RD_1LF1RE_0LF1RD_1RA0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0LD_1RF1LE_0RF1LD_1LA0RD_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2157_22 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RD_1RE0LD_0RF0RA_0LF1LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0LD_1LE0RD_0LF0LA_0RF1RD_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2157_23 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RE_1RD0LE_1RA0LF_0LD0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0LE_1LD0RE_1LA0RF_0RD0RB_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2157_24 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RF_1LE0LE_1RB0LD_0RD---_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0LF_1RE0RE_1LB0RD_0LD---_0LD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
