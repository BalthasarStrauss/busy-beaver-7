(* CTL7D_585.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 585) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_585_00 : ~halts (TM_from_str "1RB0RD_0RC1LB_0LC1LD_1RE0LE_1RG1LF_---0LD_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RB_0RC1RD_1LE0RE_1LG1RF_---0RD_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_585_01 : ~halts (TM_from_str "1RB0RD_0RC1LB_0LD1LG_0RE0LB_1RF---_1LB1RA_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RB_0RD1RG_0LE0RB_1LF---_1RB1LA_1RC0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_585_02 : ~halts (TM_from_str "1RB0RD_0RC1LC_1LA0LD_1LF0RE_1RA1RG_0LA0LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RC_1RA0RD_1RF0LE_1LA1LG_0RA0RF_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_585_03 : ~halts (TM_from_str "1RB0RD_0RC1LE_0LD1RF_1LE0LB_1RC1LD_0RA1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RE_0RD1LF_1RE0RB_1LC1RD_0LA1LG_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_585_04 : ~halts (TM_from_str "1RB0RD_0RC1LE_0LD1RF_1RE0RG_1LB0LB_---1RA_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RE_0RD1LF_1LE0LG_1RB0RB_---1LA_0LB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_585_05 : ~halts (TM_from_str "1RB0RD_0RC1LE_1LB1RD_1LB1RF_0LB0LC_1RG1RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RE_1RB1LD_1RB1LF_0RB0RC_1LG1LA_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_585_06 : ~halts (TM_from_str "1RB0RD_0RC1LG_0RD1RA_1LE1RD_0LF1LB_0LA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RG_0LD1LA_1RE1LD_0RF1RB_0RA0RF_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_585_07 : ~halts (TM_from_str "1RB0RD_0RC1RA_0LD---_1LE0RA_1LA0LF_1LG0LE_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LA_0RD---_1RE0LA_1RA0RF_1RG0RE_1RD0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_585_08 : ~halts (TM_from_str "1RB0RD_0RC1RA_0LD0LE_1LC0RF_1RC0LG_1RB---_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LA_0RD0RE_1RC0LF_1LC0RG_1LB---_1LC1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_585_09 : ~halts (TM_from_str "1RB0RD_0RC1RA_0RD---_1LD1LE_0LF0LE_1RG1LA_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LA_0LD---_1RD1RE_0RF0RE_1LG1RA_0LF1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_585_10 : ~halts (TM_from_str "1RB0RD_0RC1RA_1LC1RD_1LE0LE_1RF0LD_0RG1LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LA_1RC1LD_1RE0RE_1LF0RD_0LG1RB_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_585_11 : ~halts (TM_from_str "1RB0RD_0RC1RA_1LD1RA_0LE---_0LA0LF_0RG1LE_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LA_1RD1LA_0RE---_0RA0RF_0LG1RE_0LF0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_585_12 : ~halts (TM_from_str "1RB0RD_0RC1RA_1LD1RB_1LE0LE_0RF0LD_0LA0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LA_1RD1LB_1RE0RE_0LF0RD_0RA0LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_585_13 : ~halts (TM_from_str "1RB0RD_0RC1RA_1LD1RB_1LE0LE_0RF0LD_0LA1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LA_1RD1LB_1RE0RE_0LF0RD_0RA1LG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_585_14 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LC1RD_1RG0LE_---0LF_1LG0LB_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LB_1RC1LD_1LG0RE_---0RF_1RG0RB_1LA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_585_15 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD0LE_0LE---_0RA0LF_1LE0LG_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD0RE_0RE---_0LA0RF_1RE0RG_1RB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_585_16 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD0LE_0LE---_0RA0LF_1LE0LG_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD0RE_0RE---_0LA0RF_1RE0RG_1LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_585_17 : ~halts (TM_from_str "1RB0RD_0RC1RC_1LD0RE_1RE0LE_1LA0LF_1RA1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LC_1RD0LE_1LE0RE_1RA0RF_1LA1RG_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_585_18 : ~halts (TM_from_str "1RB0RD_0RC1RD_1LA---_1LE1RA_1RG0LF_1RE0LE_0LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LD_1RA---_1RE1LA_1LG0RF_1LE0RE_0RB1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_585_19 : ~halts (TM_from_str "1RB0RD_0RC1RD_1LD---_1RE1RA_1LG0LF_1RC1LE_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LD_1RD---_1LE1LA_1RG0RF_1LC1RE_0LD0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_585_20 : ~halts (TM_from_str "1RB0RD_0RC1RD_1LD---_1RE1RA_1LG0LF_1RG1LE_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LD_1RD---_1LE1LA_1RG0RF_1LG1RE_0LD0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_585_21 : ~halts (TM_from_str "1RB0RD_0RC1RE_0LD0LC_1LE0RF_1RA0LE_1RG0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LE_0RD0RC_1RE0LF_1LA0RE_1LG0LB_1RC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_585_22 : ~halts (TM_from_str "1RB0RD_0RC1RE_1LD1RC_1LE0RG_0RF0LD_---1RA_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LE_1RD1LC_1RE0LG_0LF0RD_---1LA_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_585_23 : ~halts (TM_from_str "1RB0RD_0RC1RF_1LD0RG_1LE0LC_1RF0LD_1RA0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LF_1RD0LG_1RE0RC_1LF0RD_1LA0LE_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_585_24 : ~halts (TM_from_str "1RB0RD_0RC1RG_0RD---_1RE0LD_1LF0RA_1LG0LG_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LG_0LD---_1LE0RD_1RF0LA_1RG0RG_1RD1RE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
