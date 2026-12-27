(* CTL7D_2395.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2395) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2395_00 : ~halts (TM_from_str "1RB---_0LC0RB_0RF1LD_0RE0LF_1LC1RA_0LG1LB_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LB_0LF1RD_0LE0RF_1RC1LA_0RG1RB_1LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2395_01 : ~halts (TM_from_str "1RB---_0LC0RD_0RE0LD_1LB1RB_1RF0LA_0RD1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LD_0LE0RD_1RB1LB_1LF0RA_0LD1LG_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2395_02 : ~halts (TM_from_str "1RB---_0LC0RD_0RE1LD_1LC1RE_1RA1LF_0LB0RG_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LD_0LE1RD_1RC1LE_1LA1RF_0RB0LG_1RA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2395_03 : ~halts (TM_from_str "1RB---_0RC0LB_1RD0LE_1RE1RG_1LF0LC_0LB1LC_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RB_1LD0RE_1LE1LG_1RF0RC_0RB1RC_0LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2395_04 : ~halts (TM_from_str "1RB---_0RC0LB_1RD1RE_1LC1RG_0RB1LF_1LC0LF_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RB_1LD1LE_1RC1LG_0LB1RF_1RC0RF_0RC1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2395_05 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0LA_1LE0RB_1RF1LD_1LG1LF_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD0RA_1RE0LB_1LF1RD_1RG1RF_1RA1LB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2395_06 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0RG_1LD0LE_0LA1RF_1LE1RB_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_0LD0LG_1RD0RE_0RA1LF_1RE1LB_1RD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2395_07 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RF_0LD1LE_1RF0LF_1RG0LE_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1RD1LF_0RD1RE_1LF0RF_1LG0RE_0LA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2395_08 : ~halts (TM_from_str "1RB---_0RC0RE_0LD1LE_0LC0LE_1RF0LG_1RA0RF_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD1RE_0RC0RE_1LF0RG_1LA0LF_1RB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2395_09 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1RE_1LB0LD_1RB1LF_0LD0LG_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1LE_1RB0RD_1LB1RF_0RD0RG_1RF1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2395_10 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0RC_1LD0LE_1LF0LC_0LG1RD_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1LD0LC_1RD0RE_1RF0RC_0RG1LD_0LA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2395_11 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RG_1LE1RG_1LF0LE_1RB0LD_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LG_1RE1LG_1RF0RE_1LB0RD_0LF0LA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2395_12 : ~halts (TM_from_str "1RB---_0RC1LB_1RD1LF_0RE1LG_1LA0LB_1RD0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RB_1LD1RF_0LE1RG_1RA0RB_1LD0RD_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2395_13 : ~halts (TM_from_str "1RB---_0RC1LG_1RD0LA_1LE0RG_1LF1LD_0LA1LA_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1LD0RA_1RE0LG_1RF1RD_0RA1RA_0LC0RD") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2395_14 : ~halts (TM_from_str "1RB---_0RC1LG_1RD0LF_1LE0RD_0RG1LF_1LC1LB_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1LD0RF_1RE0LD_0LG1RF_1RC1RB_0LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2395_15 : ~halts (TM_from_str "1RB---_0RC1RC_1RD1RB_1RE1RA_1LF1LE_1LG0LF_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1LD1LB_1LE1LA_1RF1RE_1RG0RF_0LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2395_16 : ~halts (TM_from_str "1RB---_0RC1RE_1RD0LG_1LD0LE_1LF1RA_0RC0LC_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1LD0RG_1RD0RE_1RF1LA_0LC0RC_1LF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2395_17 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RC_0LE0LF_1RC1LD_1RG0LF_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD1LC_0RE0RF_1LC1RD_1LG0RF_0LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2395_18 : ~halts (TM_from_str "1RB---_0RC1RF_1RD1LD_1LE1RG_1LC0RB_0RD1RB_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1LD1RD_1RE1LG_1RC0LB_0LD1LB_1LA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2395_19 : ~halts (TM_from_str "1RB---_0RC1RF_1RD1RB_1LE1LD_1LA0LD_0RD1RG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1LD1LB_1RE1RD_1RA0RD_0LD1LG_0RG1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2395_20 : ~halts (TM_from_str "1RB---_1LB0RC_1RG1RD_1RE0LD_1LF1RA_1RB1LC_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0LC_1LG1LD_1LE0RD_1RF1LA_1LB1RC_0RE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2395_21 : ~halts (TM_from_str "1RB---_1LC0LC_0RD1LB_0LA0RE_1RG1LF_1RD0LE_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_0LD1RB_0RA0LE_1LG1RF_1LD0RE_0RC1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2395_22 : ~halts (TM_from_str "1RB---_1LC0LD_1LA0LD_1LE1RF_1LB0LB_0RD0RG_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1RA0RD_1RE1LF_1RB0RB_0LD0LG_0LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2395_23 : ~halts (TM_from_str "1RB---_1LC0LE_1RD1RC_1LE0RF_1RB0LB_1RG0RA_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1LD1LC_1RE0LF_1LB0RB_1LG0LA_1LC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2395_24 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LB_0RE0RC_1RF0RA_1LG0LE_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1LD0RB_0LE0LC_1LF0LA_1RG0RE_0RE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
