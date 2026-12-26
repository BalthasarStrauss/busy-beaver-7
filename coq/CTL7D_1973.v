(* CTL7D_1973.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1973) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1973_00 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD0RE_1LE0LG_1RF0LD_---0RA_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD0LE_1RE0RG_1LF0RD_---0LA_1RC0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1973_01 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD0RF_0LE0LD_1RF0LC_1LA0LE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD0LF_0RE0RD_1LF0RC_1RA0RE_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1973_02 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD1LF_0LD0LE_1RA0LA_0LF1LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD1RF_0RD0RE_1LA0RA_0RF1RD_0LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1973_03 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD1RC_0LE1LG_0RA1LF_0LD---_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD1LC_0RE1RG_0LA1RF_0RD---_1RC0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1973_04 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD1RD_1LE0LD_1LF0LC_1RB---_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD1LD_1RE0RD_1RF0RC_1LB---_1LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1973_05 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LE1RE_0LC0RF_---1RG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1LD0RD_1RE1LE_0RC0LF_---1LG_1RC1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1973_06 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LE1RE_0LC1RF_---1LB_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1LD0RD_1RE1LE_0RC1LF_---1RB_1RC1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1973_07 : ~halts (TM_from_str "1RB1RG_0RC0RC_1LD1RA_1LE1LA_1RF0LD_---1LC_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LC_1RD1LA_1RE1RA_1LF0RD_---1RC_0LF0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1973_08 : ~halts (TM_from_str "1RB1RG_0RC0RC_1LD1RF_1LE0LD_1LB1LC_---1RG_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LC_1RD1LF_1RE0RD_1RB1RC_---1LG_0LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1973_09 : ~halts (TM_from_str "1RB1RG_0RC0RD_1LD1RA_0LE0LD_1RA0LF_0RD0LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LD_1RD1LA_0RE0RD_1LA0RF_0LD0RA_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1973_10 : ~halts (TM_from_str "1RB1RG_0RC0RD_1LD1RA_0LE0LD_1RA0LF_1RA0LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LD_1RD1LA_0RE0RD_1LA0RF_1LA0RA_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1973_11 : ~halts (TM_from_str "1RB1RG_0RC0RD_1RD0LF_0LE0LA_0LA1LF_1LC0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LD_1LD0RF_0RE0RA_0RA1RF_1RC0RC_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1973_12 : ~halts (TM_from_str "1RB1RG_0RC0RD_1RD0LF_0LE0LA_0LE1LF_1LC0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LD_1LD0RF_0RE0RA_0RE1RF_1RC0RC_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1973_13 : ~halts (TM_from_str "1RB1RG_0RC0RD_1RD0LF_0LE0LA_1RA1LF_1LC0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LD_1LD0RF_0RE0RA_1LA1RF_1RC0RC_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1973_14 : ~halts (TM_from_str "1RB1RG_0RC0RE_0LD0RA_1LE1LB_0LA0LF_1LC0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LE_0RD0LA_1RE1RB_0RA0RF_1RC0RE_1LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1973_15 : ~halts (TM_from_str "1RB1RG_0RC0RE_1LD---_1LE0LG_1RA0LF_1LE0LC_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LE_1RD---_1RE0RG_1LA0RF_1RE0RC_1RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1973_16 : ~halts (TM_from_str "1RB1RG_0RC0RE_1LD1RB_0LE0LF_1RA0LC_1LE1LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LE_1RD1LB_0RE0RF_1LA0RC_1RE1RB_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1973_17 : ~halts (TM_from_str "1RB1RG_0RC0RE_1LD1RC_1LE0LC_0RF1LF_1RA0LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LE_1RD1LC_1RE0RC_0LF1RF_1LA0RF_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1973_18 : ~halts (TM_from_str "1RB1RG_0RC0RE_1RD0LF_1RE0LF_1LD0RA_0RG1LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LE_1LD0RF_1LE0RF_1RD0LA_0LG1RC_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1973_19 : ~halts (TM_from_str "1RB1RG_0RC0RE_1RD0LF_1RE0LF_1LD0RA_1LD1LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LE_1LD0RF_1LE0RF_1RD0LA_1RD1RC_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1973_20 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD---_1LD1LE_1LA0LD_0RA1RG_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1RD---_1RD1RE_1RA0RD_0LA1LG_1LD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1973_21 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD0LF_0LE1LB_1LB0RC_1RA0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1RD0RF_0RE1RB_1RB0LC_1LA0RC_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1973_22 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD0RA_0LE1RA_1LA0RD_1RD---_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1RD0LA_0RE1LA_1RA0LD_1LD---_0RD0RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1973_23 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD0RF_0LE0LF_1RA0LD_1RE0LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1RD0LF_0RE0RF_1LA0RD_1LE0RD_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1973_24 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD1LC_0LE0RE_1RA0LC_0RC1RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1RD1RC_0RE0LE_1LA0RC_0LC1LE_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
