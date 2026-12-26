(* CTL7D_1182.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1182) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1182_00 : ~halts (TM_from_str "1RB1LF_0LC1RF_0RA0LD_1LE0LB_1LA1LD_1RG1LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LF_0LA0RD_1RE0RB_1RA1RD_1LG1RD_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1182_01 : ~halts (TM_from_str "1RB1LF_0LC1RF_0RE1LD_1LC0LC_1LG0RA_1RE0LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LF_0LE1RD_1RC0RC_1RG0LA_1LE0RA_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1182_02 : ~halts (TM_from_str "1RB1LF_0LC1RF_0RE1LD_1LC0LC_1RG0RA_1RE0LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LF_0LE1RD_1RC0RC_1LG0LA_1LE0RA_---0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1182_03 : ~halts (TM_from_str "1RB1LF_0LC1RF_0RE1LD_1LC0LC_1RG0RA_1RE0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LF_0LE1RD_1RC0RC_1LG0LA_1LE0RA_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1182_04 : ~halts (TM_from_str "1RB1LF_0LC1RF_0RE1LD_1LC1LG_---0RA_1RE0LA_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LF_0LE1RD_1RC1RG_---0LA_1LE0RA_1RD0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1182_05 : ~halts (TM_from_str "1RB1LF_0LC1RF_1RD1LC_1RE0LD_1RA0RG_1LE1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LF_1LD1RC_1LE0RD_1LA0LG_1RE1LF_---1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1182_06 : ~halts (TM_from_str "1RB1LF_0LC1RF_1RG1LD_0LE0RB_1LA1LD_1LC1RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LF_1LG1RD_0RE0LB_1RA1RD_1RC1LD_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1182_07 : ~halts (TM_from_str "1RB1LF_0LC1RF_1RG1LD_0LE0RB_1LA1RB_1LC1RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LF_1LG1RD_0RE0LB_1RA1LB_1RC1LD_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1182_08 : ~halts (TM_from_str "1RB1LF_0LC1RG_---1RD_1LE1RE_0RA0LD_1LG1LA_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LG_---1LD_1RE1LE_0LA0RD_1RG1RA_0LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1182_09 : ~halts (TM_from_str "1RB1LF_0LC1RG_1LE0LD_1RE0LG_1LA0RD_1RG---_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LG_1RE0RD_1LE0RG_1RA0LD_1LG---_1RD0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1182_10 : ~halts (TM_from_str "1RB1LF_0LC1RG_1RE1RD_0RB0LD_1LF0RC_0RF1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LG_1LE1LD_0LB0RD_1RF0LC_0LF1RC_0LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1182_11 : ~halts (TM_from_str "1RB1LF_0LC1RG_1RF1LD_1LE0LB_1RF1LC_---0RB_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LG_1LF1RD_1RE0RB_1LF1RC_---0LB_1LD1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1182_12 : ~halts (TM_from_str "1RB1LF_0RC---_0LD0RD_1LE0RG_1LF0LB_1RG1LD_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_0RD0LD_1RE0LG_1RF0RB_1LG1RD_0RA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1182_13 : ~halts (TM_from_str "1RB1LF_0RC---_0LD1RF_0LE1LD_0LA1LE_0RG0RA_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_0RD1LF_0RE1RD_0RA1RE_0LG0LA_1LC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1182_14 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0RF_1LE1LG_0LF0RG_0LA0LD_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_0LD0LF_1RE1RG_0RF0LG_0RA0RD_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1182_15 : ~halts (TM_from_str "1RB1LF_0RC---_0RD1RB_0RE1RF_1LD1LE_0LA0RG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_0LD1LB_0LE1LF_1RD1RE_0RA0LG_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1182_16 : ~halts (TM_from_str "1RB1LF_0RC---_0RD1RB_0RE1RF_1LD1LE_0LA0RG_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_0LD1LB_0LE1LF_1RD1RE_0RA0LG_1RE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1182_17 : ~halts (TM_from_str "1RB1LF_0RC---_0RD1RB_1LE1RG_0LF0LF_0LA0RE_0RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_0LD1LB_1RE1LG_0RF0RF_0RA0LE_0LE0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1182_18 : ~halts (TM_from_str "1RB1LF_0RC---_0RD1RB_1LE1RG_0LF0LF_0LA0RE_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_0LD1LB_1RE1LG_0RF0RF_0RA0LE_1LE0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1182_19 : ~halts (TM_from_str "1RB1LF_0RC---_0RD1RB_1RE0LC_1LF0LA_0LA0LG_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_0LD1LB_1LE0RC_1RF0RA_0RA0RG_0RE0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1182_20 : ~halts (TM_from_str "1RB1LF_0RC---_0RD1RB_1RE0LG_1RF1RC_0LA1LG_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_0LD1LB_1LE0RG_1LF1LC_0RA1RG_0RF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1182_21 : ~halts (TM_from_str "1RB1LF_0RC---_0RD1RB_1RE1RE_1LF0LA_0LA0LG_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_0LD1LB_1LE1LE_1RF0RA_0RA0RG_0RE0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1182_22 : ~halts (TM_from_str "1RB1LF_0RC---_0RD1RB_1RE1RF_0LF1LE_0LA0RG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_0LD1LB_1LE1LF_0RF1RE_0RA0LG_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1182_23 : ~halts (TM_from_str "1RB1LF_0RC---_0RD1RD_1LD0RE_1RA1LE_1RG0LA_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_0LD1LD_1RD0LE_1LA1RE_1LG0RA_1RE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1182_24 : ~halts (TM_from_str "1RB1LF_0RC---_0RD1RD_1RE0LA_0LA0RG_0LE0LD_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_0LD1LD_1LE0RA_0RA0LG_0RE0RD_1RF0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
