(* CTL7D_3605.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3605) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3605_00 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1RB_1LE0LC_1RC0LF_1LD0LF_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD1LB_1RE0RC_1LC0RF_1RD0RF_0RB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3605_01 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0LF_1RE1RA_1LF0RG_1LC0LC_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1LD0RF_1LE1LA_1RF0LG_1RC0RC_0RC1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3605_02 : ~halts (TM_from_str "1RB---_0RC1RD_1RD1LE_1LE0LD_1LF1LC_1RG0LE_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1LD1RE_1RE0RD_1RF1RC_1LG0RE_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3605_03 : ~halts (TM_from_str "1RB---_0RC1RG_0RD0LF_0LE1RE_1LF0RA_1LC0LE_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_0LD0RF_0RE1LE_1RF0LA_1RC0RE_1LC1LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3605_04 : ~halts (TM_from_str "1RB---_1LB1LC_0LD0LC_1LE1RG_1RF0LE_1LC0RD_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1RC_0RD0RC_1RE1LG_1LF0RE_1RC0LD_1LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3605_05 : ~halts (TM_from_str "1RB---_1LC0LB_0LD1LC_1RE0LE_0RF0LG_0LA0RC_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0RD1RC_1LE0RE_0LF0RG_0RA0LC_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3605_06 : ~halts (TM_from_str "1RB---_1LC0LE_0RD1LD_1LE0LF_1LB0RA_1RC0LG_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0LD1RD_1RE0RF_1RB0LA_1LC0RG_0RD1RF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3605_07 : ~halts (TM_from_str "1RB---_1LC0LE_1RC0RD_1RE0RB_1LF0RA_0RG1LF_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1LC0LD_1LE0LB_1RF0LA_0LG1RF_1RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3605_08 : ~halts (TM_from_str "1RB---_1LC0RB_0LE0RD_0LF1LA_0RF1LD_1RB0LG_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_0RE0LD_0RF1RA_0LF1RD_1LB0RG_0RE1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3605_09 : ~halts (TM_from_str "1RB---_1LC0RB_0RF0LD_0LE1LF_1RF---_1LB0LG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_0LF0RD_0RE1RF_1LF---_1RB0RG_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3605_10 : ~halts (TM_from_str "1RB---_1LC0RB_0RG0LD_0LE1LG_0RF---_1RA0LC_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_0LG0RD_0RE1RG_0LF---_1LA0RC_1RB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3605_11 : ~halts (TM_from_str "1RB---_1LC0RB_1LE0LD_1RA0LA_1RF0LB_1LE0RG_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RE0RD_1LA0RA_1LF0RB_1RE0LG_1RB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3605_12 : ~halts (TM_from_str "1RB---_1LC0RD_0RA1LD_0LC0RE_1LF0LG_1RG0LD_0LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0LA1RD_0RC0LE_1RF0RG_1LG0RD_0RF1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3605_13 : ~halts (TM_from_str "1RB---_1LC0RD_0RA1LD_0LC1RE_1RC0LF_0LG0LG_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0LA1RD_0RC1LE_1LC0RF_0RG0RG_0RD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3605_14 : ~halts (TM_from_str "1RB---_1LC0RD_1LA1LB_1RF0LE_1LE1LF_0LC0RG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RA1RB_1LF0RE_1RE1RF_0RC0LG_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3605_15 : ~halts (TM_from_str "1RB---_1LC0RD_1LD0LC_0RE1RF_0RA1RF_0RG1RB_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RD0RC_0LE1LF_0LA1LF_0LG1LB_1RB0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3605_16 : ~halts (TM_from_str "1RB---_1LC0RE_1RD0LC_1LE0RF_0LB0LE_1LC1RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LD0RC_1RE0LF_0RB0RE_1RC1LG_1LF0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3605_17 : ~halts (TM_from_str "1RB---_1LC0RF_0LG1LD_1LE0LB_0LF0LG_0RA0LF_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RG1RD_1RE0RB_0RF0RG_0LA0RF_0RD0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3605_18 : ~halts (TM_from_str "1RB---_1LC0RF_0RA0LD_0LE0LG_1RC1LE_1RB1RC_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LA0RD_0RE0RG_1LC1RE_1LB1LC_0LC0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3605_19 : ~halts (TM_from_str "1RB---_1LC0RF_1LG0LD_0LE1LA_0RF0LF_0RB1RB_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RG0RD_0RE1RA_0LF0RF_0LB1LB_1RD0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3605_20 : ~halts (TM_from_str "1RB---_1LC0RG_1RD1LC_1RF0LE_0LC1LD_1LD1RA_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LD1RC_1LF0RE_0RC1RD_1RD1LA_1LB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3605_21 : ~halts (TM_from_str "1RB---_1LC1LB_0LD0LC_1RD0RE_1RF0LB_1RA1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_0RD0RC_1LD0LE_1LF0RB_1LA1LG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3605_22 : ~halts (TM_from_str "1RB---_1LC1LB_0RE0LD_0LB0LD_1RA1RF_1RF0RG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_0LE0RD_0RB0RD_1LA1LF_1LF0LG_1LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3605_23 : ~halts (TM_from_str "1RB---_1LC1LE_1RD0LC_1LE0RF_1RG1LB_1RD0RE_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1LD0RC_1RE0LF_1LG1RB_1LD0LE_0LA0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3605_24 : ~halts (TM_from_str "1RB---_1LC1LE_1RF1LD_1RE0LC_1RC1LB_0RG0LB_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1LF1RD_1LE0RC_1LC1RB_0LG0RB_0LA1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
