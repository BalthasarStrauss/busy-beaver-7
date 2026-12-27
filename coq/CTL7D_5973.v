(* CTL7D_5973.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5973) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5973_00 : ~halts (TM_from_str "1RB---_1LB0LC_1RD0LE_1LC0RA_0RF1LC_1LE1RG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0RC_1LD0RE_1RC0LA_0LF1RC_1RE1LG_1LA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5973_01 : ~halts (TM_from_str "1RB---_1LB0LC_1RD0LG_0RE1LD_1RF0LD_1RA1RE_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0RC_1LD0RG_0LE1RD_1LF0RD_1LA1LE_0LB0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5973_02 : ~halts (TM_from_str "1RB---_1LC0LG_0RE1LD_1LB0LD_1LA1RF_0RD1RF_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_0LE1RD_1RB0RD_1RA1LF_0LD1LF_1RA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5973_03 : ~halts (TM_from_str "1RB---_1LC0LG_1LE0RD_1RC1RD_0RD1LF_1LC1LB_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1RE0LD_1LC1LD_0LD1RF_1RC1RB_0RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5973_04 : ~halts (TM_from_str "1RB---_1LC0RE_1LD1LC_0RE0LG_1RB0RF_1RG1RE_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RD1RC_0LE0RG_1LB0LF_1LG1LE_0RC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5973_05 : ~halts (TM_from_str "1RB---_1LC0RE_1RA0RD_0LG0LE_1RF0LC_1LG0RB_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LA0LD_0RG0RE_1LF0RC_1RG0LB_0LA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5973_06 : ~halts (TM_from_str "1RB---_1LC0RF_0RB1LD_1RE0LC_1RA0LE_1RG0LE_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LB1RD_1LE0RC_1LA0RE_1LG0RE_1LD0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5973_07 : ~halts (TM_from_str "1RB---_1LC1LB_0RD0LB_1RF0RE_1LD0RG_0RA1RE_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_0LD0RB_1LF0LE_1RD0LG_0LA1LE_1LC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5973_08 : ~halts (TM_from_str "1RB---_1LC1LE_1LA1LD_1LB0LD_0RF0RB_0RG0LE_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1RA1RD_1RB0RD_0LF0LB_0LG0RE_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5973_09 : ~halts (TM_from_str "1RB---_1LC1RD_0RA0LD_1RE0LF_1RB0RA_1RC0LG_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LA0RD_1LE0RF_1LB0LA_1LC0RG_0LG1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5973_10 : ~halts (TM_from_str "1RB---_1LC1RE_0LC0LD_1LA1RG_0RF---_1LB0LB_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RC0RD_1RA1LG_0LF---_1RB0RB_0LG0LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5973_11 : ~halts (TM_from_str "1RB---_1LC1RE_1RG1LD_0RB1LC_1RC0LF_0LD1RC_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LG1RD_0LB1RC_1LC0RF_0RD1LC_1LA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5973_12 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1LD_0LB1LG_1LA0RG_0RB1RB_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RE1RD_0RB1RG_1RA0LG_0LB1LB_1RF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5973_13 : ~halts (TM_from_str "1RB---_1RC0LA_1LD0RB_1RC1LE_0RC1LF_1LG0LD_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RA_1RD0LB_1LC1RE_0LC1RF_1RG0RD_0RA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5973_14 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RG_1LE0LD_0RF0LG_0RB0RA_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LG_1RE0RD_0LF0RG_0LB0LA_1LF1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5973_15 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RG_0RD1LE_1RF0LB_0LA0RF_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB1LG_0LD1RE_1LF0RB_0RA0LF_0RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5973_16 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1LA_0LB1LC_0RB0LF_1LF0LG_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD1RA_0RB1RC_0LB0RF_1RF0RG_1LA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5973_17 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RA_1RD0LE_0RE1LF_0LG0LF_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LA_1LD0RE_0LE1RF_0RG0RF_0LB0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5973_18 : ~halts (TM_from_str "1RB---_1RC1LC_1RD1LE_1LE1RC_1RF0LE_0RG1RA_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_1LD1RE_1RE1LC_1LF0RE_0LG1LA_0RD0LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5973_19 : ~halts (TM_from_str "1RB---_1RC1LD_1LC0RD_0RG0LE_1LE1LF_0LA1RG_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1RC0LD_0LG0RE_1RE1RF_0RA1LG_0LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5973_20 : ~halts (TM_from_str "1RB---_1RC1RE_0LD1RD_0RF1LE_1RB0LF_1RA0LG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_0RD1LD_0LF1RE_1LB0RF_1LA0RG_0RE0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5973_21 : ~halts (TM_from_str "1RB0LA_0RC---_1LC1LD_0RA0LE_1RG0LF_0LG1RC_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_1RC1RD_0LA0RE_1LG0RF_0RG1LC_0LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5973_22 : ~halts (TM_from_str "1RB0LA_0RC0RB_0LD1RF_1LE1RE_0LF0LA_0RB1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LB_0RD1LF_1RE1LE_0RF0RA_0LB1LG_1LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5973_23 : ~halts (TM_from_str "1RB0LA_0RC0RF_0LD1LF_1LE1RE_1RD0LA_1RG---_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LF_0RD1RF_1RE1LE_1LD0RA_1LG---_0LB0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5973_24 : ~halts (TM_from_str "1RB0LA_0RC1LF_1RD1RC_1RE0LB_1LB---_0RA0LG_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RF_1LD1LC_1LE0RB_1RB---_0LA0RG_0LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
