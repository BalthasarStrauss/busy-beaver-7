(* CTL7D_6654.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6654) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6654_00 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RA_1LE1RE_0LA0RD_1RC1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD0LA_1RE1LE_0RA0LD_1LC1LG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6654_01 : ~halts (TM_from_str "1RB0LF_0LB1RC_1RD0LF_0RE0RG_1LF1RF_0LA0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1LC_1LD0RF_0LE0LG_1RF1LF_0RA0LE_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6654_02 : ~halts (TM_from_str "1RB0LF_1LC0RG_---1LD_1LE1LC_1RA1LA_1RG1RF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_---1RD_1RE1RC_1LA1RA_1LG1LF_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6654_03 : ~halts (TM_from_str "1RB0LF_1LC1LG_1RD1LB_---0RE_1RA0RA_0RB1LB_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RG_1LD1RB_---0LE_1LA0LA_0LB1RB_0RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6654_04 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LE0RD_1LF0RC_0LD---_1RC0LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RE0LD_1RF0LC_0RD---_1LC0RG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6654_05 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RG_1LE0LF_0RD0RA_1LG0LE_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LG_1RE0RF_0LD0LA_1RG0RE_1LF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6654_06 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RG_1LE0LF_1LG0RA_1LG0LE_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LG_1RE0RF_1RG0LA_1RG0RE_1LF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6654_07 : ~halts (TM_from_str "1RB0LF_1RC0RE_0RD0RG_1LE1RF_0LA0LC_0LA0RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_0LD0LG_1RE1LF_0RA0RC_0RA0LD_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6654_08 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD1RG_---0LE_1RA1LE_1LG1LA_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD1LG_---0RE_1LA1RE_1RG1RA_0LD1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6654_09 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD1LE_---1LC_0RA1RG_1RG1RE_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD1RE_---1RC_0LA1LG_1LG1LE_1LA0RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6654_10 : ~halts (TM_from_str "1RB0LG_0RC0LA_0LD1LC_1LE0RF_1RF0LE_1LB0RD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RA_0RD1RC_1RE0LF_1LF0RE_1RB0LD_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6654_11 : ~halts (TM_from_str "1RB0LG_0RC1RB_1RD0RA_0LE1LF_1LC1LD_0LA1RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1LD0LA_0RE1RF_1RC1RD_0RA1LB_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6654_12 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LA1LD_1LA1RB_---0RF_1LE0RG_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0RA1RD_1RA1LB_---0LF_1RE0LG_1RC1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6654_13 : ~halts (TM_from_str "1RB0LG_1LC1LD_0LF0LD_1LE0RF_0LB0RB_1LA1RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RD_0RF0RD_1RE0LF_0RB0LB_1RA1LA_---0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6654_14 : ~halts (TM_from_str "1RB0RA_0RC0RE_1LD0LG_0LE1LC_1LF1LD_1RA0RC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LE_1RD0RG_0RE1RC_1RF1RD_1LA0LC_0LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6654_15 : ~halts (TM_from_str "1RB0RA_1RC0LG_0LD1RD_0RA0RE_1RF---_1LG0LG_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RG_0RD1LD_0LA0LE_1LF---_1RG0RG_0LC0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6654_16 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD1LE_1RA0RC_0LC1LF_1LE1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LC_1RD1RE_1LA0LC_0RC1RF_1RE1RG_0RC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6654_17 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD1LG_1RA0RE_1LG1LF_0LC---_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LC_1RD1RG_1LA0LE_1RG1RF_0RC---_0RC1RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6654_18 : ~halts (TM_from_str "1RB0RA_1RC1RG_1RD1RA_1LE1LF_1RA0LF_0RB0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LG_1LD1LA_1RE1RF_1LA0RF_0LB0RD_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6654_19 : ~halts (TM_from_str "1RB0RB_0RC0RE_1LD1LG_0RE---_0RG0LF_1LE1LD_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LE_1RD1RG_0LE---_0LG0RF_1RE1RD_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6654_20 : ~halts (TM_from_str "1RB0RB_1LC0LD_0RE1LD_1LB1RF_0RA1RD_0RA0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RD_0LE1RD_1RB1LF_0LA1LD_0LA0LG_---0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6654_21 : ~halts (TM_from_str "1RB0RB_1LC1LE_0RG1RD_0RA0LE_---1LF_1LC0LF_1LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RE_0LG1LD_0LA0RE_---1RF_1RC0RF_1RG1LC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6654_22 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LD1RA_1LG0RE_0RF---_0RB1RG_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0RD1LA_1RG0LE_0LF---_0LB1LG_0LC0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6654_23 : ~halts (TM_from_str "1RB0RC_1LA0LD_1RD0LD_1LC1LE_0RB0RF_---1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RD_1LD0RD_1RC1RE_0LB0LF_---1LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6654_24 : ~halts (TM_from_str "1RB0RD_0RC0RA_1RD0RE_1LE0LB_0LG1LF_0LG---_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LA_1LD0LE_1RE0RB_0RG1RF_0RG---_0RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
