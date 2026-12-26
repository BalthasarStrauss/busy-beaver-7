(* CTL7D_2216.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2216) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2216_00 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RA_1RF1LE_0LD0LE_1LG1RF_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LA_1LF1RE_0RD0RE_1RG1LF_1RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2216_01 : ~halts (TM_from_str "1RB---_1RC1RG_1LC1LD_0LF1RE_1LF0RD_1RA0LC_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RC1RD_0RF1LE_1RF0LD_1LA0RC_1LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2216_02 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0LF_1LE0LE_1RF0LD_1RC0RA_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0RF_1RE0RE_1LF0RD_1LC0LA_1LC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2216_03 : ~halts (TM_from_str "1RB0LA_0LB1RC_1RD---_0RE0RG_1LE0LF_1LF1LA_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RB1LC_1LD---_0LE0LG_1RE0RF_1RF1RA_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2216_04 : ~halts (TM_from_str "1RB0LA_0LC---_1RD1LC_0LE0RE_1RF1LG_0RC0RA_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC---_1LD1RC_0RE0LE_1LF1RG_0LC0LA_1LE0RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2216_05 : ~halts (TM_from_str "1RB0LA_0LC0RE_0LD1LC_1RA0LD_0LF1RF_1RG1LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LE_0RD1RC_1LA0RD_0RF1LF_1LG1RD_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2216_06 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LA1RD_1LB0RD_0RG1LF_0LD---_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LE_1RA1LD_1RB0LD_0LG1RF_0RD---_0LF0LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2216_07 : ~halts (TM_from_str "1RB0LA_0LC1LD_1LB1LA_1RC0RE_1LB1RF_0RD0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1RD_1RB1RA_1LC0LE_1RB1LF_0LD0LG_1LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2216_08 : ~halts (TM_from_str "1RB0LA_0LC1RD_0RA1LB_1LE0RF_1RA1LD_0RC1RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LD_0LA1RB_1RE0LF_1LA1RD_0LC1LG_---0LB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2216_09 : ~halts (TM_from_str "1RB0LA_0LC1RF_1LD1LC_0LE1LG_0RA1RE_---0RE_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LF_1RD1RC_0RE1RG_0LA1LE_---0LE_0RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2216_10 : ~halts (TM_from_str "1RB0LA_0RC0LF_1RD1LE_1LE1RG_0RF0LD_---1RA_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RF_1LD1RE_1RE1LG_0LF0RD_---1LA_1RC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2216_11 : ~halts (TM_from_str "1RB0LA_0RC0RA_1LD1RF_1LE0LE_1RB0LD_---1RG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_1RD1LF_1RE0RE_1LB0RD_---1LG_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2216_12 : ~halts (TM_from_str "1RB0LA_0RC0RB_1LD0LG_1LE1RE_0RF0LC_0RA1LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LB_1RD0RG_1RE1LE_0LF0RC_0LA1RF_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2216_13 : ~halts (TM_from_str "1RB0LA_0RC0RD_1RD---_0LE0RF_1RF0LE_1LA0LG_1RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LD_1LD---_0RE0LF_1LF0RE_1RA0RG_1LG1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2216_14 : ~halts (TM_from_str "1RB0LA_0RC0RE_1LD0RG_0LE0RA_1RF0LD_1LA---_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LE_1RD0LG_0RE0LA_1LF0RD_1RA---_0LB1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2216_15 : ~halts (TM_from_str "1RB0LA_0RC0RE_1LD1RB_1LA1LA_0LA0LF_1LE0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LE_1RD1LB_1RA1RA_0RA0RF_1RE0RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2216_16 : ~halts (TM_from_str "1RB0LA_0RC0RF_1RD1RE_1LA0LG_0LF0RA_---1RG_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LF_1LD1LE_1RA0RG_0RF0LA_---1LG_1RD1LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2216_17 : ~halts (TM_from_str "1RB0LA_0RC0RG_1RD0RD_1LE1RF_1LF1LE_1RA1LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LG_1LD0LD_1RE1LF_1RF1RE_1LA1RA_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2216_18 : ~halts (TM_from_str "1RB0LA_0RC1LC_1LD1RE_1LB0LE_1LG0RF_---0RA_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RC_1RD1LE_1RB0RE_1RG0LF_---0LA_1RD1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2216_19 : ~halts (TM_from_str "1RB0LA_0RC1LC_1LD1RF_1LE0LE_1RF0LD_0RG0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RC_1RD1LF_1RE0RE_1LF0RD_0LG0LA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2216_20 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0RD_1LA1RE_1LF0RF_---0RG_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0LD_1RA1LE_1RF0LF_---0LG_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2216_21 : ~halts (TM_from_str "1RB0LA_0RC1RC_1RD0LG_0LE0RF_0LA1LD_0RC0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LC_1LD0RG_0RE0LF_0RA1RD_0LC0LA_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2216_22 : ~halts (TM_from_str "1RB0LA_0RC1RF_0RD1RC_0RE1RA_1LE1LB_1RG0LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_0LD1LC_0LE1LA_1RE1RB_1LG0RF_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2216_23 : ~halts (TM_from_str "1RB0LA_1LC---_1LD1RC_1LG0RE_1LD1RF_0RB0RE_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC---_1RD1LC_1RG0LE_1RD1LF_0LB0LE_0RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2216_24 : ~halts (TM_from_str "1RB0LA_1LC0RA_0LF1LD_1RE0RG_---0LF_1RA1LC_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LA_0RF1RD_1LE0LG_---0RF_1LA1RC_1RC1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
