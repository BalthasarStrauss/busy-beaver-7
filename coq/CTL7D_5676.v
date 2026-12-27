(* CTL7D_5676.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5676) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5676_00 : ~halts (TM_from_str "1RB---_1LC0RA_0LF1RD_0RE0RD_0RB0LG_0LC1LA_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_0RF1LD_0LE0LD_0LB0RG_0RC1RA_1RG0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5676_01 : ~halts (TM_from_str "1RB---_1LC0RC_1RD1RC_1LE0LC_0LG0LF_0LE0RA_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LD1LC_1RE0RC_0RG0RF_0RE0LA_1LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5676_02 : ~halts (TM_from_str "1RB---_1LC0RD_1LE1RB_0LC0RB_0LF1LA_1LB0LG_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RE1LB_0RC0LB_0RF1RA_1RB0RG_1LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5676_03 : ~halts (TM_from_str "1RB---_1LC1LB_1LG0RD_1LB0RE_1LF1RC_1LA1RE_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1RG0LD_1RB0LE_1RF1LC_1RA1LE_1LF0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5676_04 : ~halts (TM_from_str "1RB---_1LC1LE_0LD0RD_1RA1LB_0RG1RF_1LD0RE_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_0RD0LD_1LA1RB_0LG1LF_1RD0LE_0RB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5676_05 : ~halts (TM_from_str "1RB---_1LC1LF_0RE1LD_1LB0LD_0RD1RE_1LA0RG_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_0LE1RD_1RB0RD_0LD1LE_1RA0LG_0RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5676_06 : ~halts (TM_from_str "1RB---_1LC1RA_1LE0RD_0LF0RB_1RE0LF_0LC0LG_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LA_1RE0LD_0RF0LB_1LE0RF_0RC0RG_0LA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5676_07 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE0LB_0RF0RA_1RG1LB_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE0RB_0LF0LA_1LG1RB_1RB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5676_08 : ~halts (TM_from_str "1RB---_1LC1RD_0RF0LD_1RE1LF_1RB0RA_1RE0RG_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LF0RD_1LE1RF_1LB0LA_1LE0LG_0LD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5676_09 : ~halts (TM_from_str "1RB---_1LC1RF_0RB0LD_1LE0RA_1LC0RF_1RG1RE_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0LB0RD_1RE0LA_1RC0LF_1LG1LE_0RC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5676_10 : ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_0LB0LE_1LD0LB_1RG1RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LE0RD_0RB0RE_1RD0RB_1LG1LA_0LC0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5676_11 : ~halts (TM_from_str "1RB---_1LC1RG_0RE0LD_0LC0LB_1RF0RG_1RC1LF_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0LE0RD_0RC0RB_1LF0LG_1LC1RF_0LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5676_12 : ~halts (TM_from_str "1RB---_1RC0LD_1LD1RB_1RG0LE_0RG1LF_1LE0LB_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD1LB_1LG0RE_0LG1RF_1RE0RB_0LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5676_13 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RG_0LD0LE_1LD1LF_0LA0RG_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD0LG_0RD0RE_1RD1RF_0RA0LG_1RA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5676_14 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RF_1RA0LE_0LD1LB_1RC1RF_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LF_1LA0RE_0RD1RB_1LC1LF_0LF0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5676_15 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RA_1LF0LE_1RB0LD_0LG0RD_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LA_1RF0RE_1LB0RD_0RG0LD_0LE0LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5676_16 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RG_0RC1LE_1RA1LF_1LD0LF_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LG_0LC1RE_1LA1RF_1RD0RF_0LE1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5676_17 : ~halts (TM_from_str "1RB---_1RC1LE_1RD1RA_0LB0RF_1LD0LE_1RD1RG_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1LD1LA_0RB0LF_1RD0RE_1LD1LG_1LF0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5676_18 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0LG_1LA1LE_1LF0LE_1LG0RB_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0RG_1RA1RE_1RF0RE_1RG0LB_1RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5676_19 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RD_1RE1LE_0LF0LE_0RG1RB_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LD_1LE1RE_0RF0RE_0LG1LB_0LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5676_20 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1RG_0LF0LE_0RG0LD_0RB1LE_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD1LG_0RF0RE_0LG0RD_0LB1RE_0LC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5676_21 : ~halts (TM_from_str "1RB0LA_0RC1LE_1LD1RC_0LB1LA_0RF0RC_1RB1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RE_1RD1LC_0RB1RA_0LF0LC_1LB1LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5676_22 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD1RF_1LE0RB_1RG0LA_0RD---_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD1LF_1RE0LB_1LG0RA_0LD---_1RE1LB") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5676_23 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RF_1LE1RE_1RD0LA_0RB0LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LG_0RD1LF_1RE1LE_1LD0RA_0LB0RF_1RF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5676_24 : ~halts (TM_from_str "1RB0LA_1LC1RA_0LB1RD_0RF1LE_1RF0LE_0RC0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LA_0RB1LD_0LF1RE_1LF0RE_0LC0LG_1RF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
