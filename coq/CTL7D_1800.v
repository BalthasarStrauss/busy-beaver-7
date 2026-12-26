(* CTL7D_1800.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1800) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1800_00 : ~halts (TM_from_str "1RB---_0LC0RC_1RE1LD_0LB1LC_1RF0RD_0RG0RG_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1LE1RD_0RB1RC_1LF0LD_0LG0LG_0LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1800_01 : ~halts (TM_from_str "1RB---_0LC0RD_1RC0RD_1LE1RG_1LF0LF_0LC0LE_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LD_1LC0LD_1RE1LG_1RF0RF_0RC0RE_1LA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1800_02 : ~halts (TM_from_str "1RB---_0LC0RE_0RG0LD_1LE0LG_1RF0LD_0LB0RC_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_0LG0RD_1RE0RG_1LF0RD_0RB0LC_1RD1RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1800_03 : ~halts (TM_from_str "1RB---_0RC0LB_0RD0LG_0LE1RA_1RF1RC_1LC0RG_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RB_0LD0RG_0RE1LA_1LF1LC_1RC0LG_1LE0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1800_04 : ~halts (TM_from_str "1RB---_0RC0LC_1LD0LG_1RE0LC_1RF0RD_1LG0RA_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_1RD0RG_1LE0RC_1LF0LD_1RG0LA_1RC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1800_05 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LF_1RE1RG_0LF1LE_1RB1LF_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RF_1LE1LG_0RF1RE_1LB1RF_1LA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1800_06 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0RF_1LD0LE_0LA1RA_0RB0RG_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD0LF_1RD0RE_0RA1LA_0LB0LG_0LC0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1800_07 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0RF_1LD0LE_0LA1RA_1LG0RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD0LF_1RD0RE_0RA1LA_1RG0LB_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1800_08 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0RF_1LD0LE_0LA1RF_0RB0RB_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_0LD0LF_1RD0RE_0RA1LF_0LB0LB_0RG1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1800_09 : ~halts (TM_from_str "1RB---_0RC0RA_1LB1RD_1RE1RB_1LF0LD_0LG0LF_1RG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1RB1LD_1LE1LB_1RF0RD_0RG0RF_1LG1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1800_10 : ~halts (TM_from_str "1RB---_0RC0RB_1RD1RB_1LE0RD_0LF0LB_1LG0LE_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD1LB_1RE0LD_0RF0RB_1RG0RE_1RB0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1800_11 : ~halts (TM_from_str "1RB---_0RC0RD_1LD1RF_1LE1RD_0RC0LF_1RA0LG_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RD1LF_1RE1LD_0LC0RF_1LA0RG_1LF0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1800_12 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0LD_1LE0LC_1RF0LC_0RB0RG_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0RD_1RE0RC_1LF0RC_0LB0LG_0RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1800_13 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0RC_1LD0LE_1LF0LC_0LG0LB_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1LD0LC_1RD0RE_1RF0RC_0RG0RB_0LA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1800_14 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RF_1LE1LC_1LA1LF_0LD0RB_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LF_1RE1RC_1RA1RF_0RD0LB_1LF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1800_15 : ~halts (TM_from_str "1RB---_0RC1RA_1RD1RB_1RE0RD_1RF0LC_1LG0LF_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD1LB_1LE0LD_1LF0RC_1RG0RF_1LE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1800_16 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RG_1LE0RG_0LF0LD_1LA1LB_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LG_1RE0LG_0RF0RD_1RA1RB_0RB1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1800_17 : ~halts (TM_from_str "1RB---_0RC1RC_1LD1RF_1RB0LE_1RA0LD_0LF0LG_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD1LF_1LB0RE_1LA0RD_0RF0RG_1LB0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1800_18 : ~halts (TM_from_str "1RB---_0RC1RE_0RD0LG_0RE0LD_1RF1RA_1LC0LC_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_0LD0RG_0LE0RD_1LF1LA_1RC0RC_1LA1RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1800_19 : ~halts (TM_from_str "1RB---_1LB1RC_1RA1RD_0RE1LG_0RF1LG_1LB1RF_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1LA1LD_0LE1RG_0LF1RG_1RB1LF_1LC0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1800_20 : ~halts (TM_from_str "1RB---_1LC0LA_1RF0LD_1LE0RC_1LB1LD_0LF0RG_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RA_1LF0RD_1RE0LC_1RB1RD_0RF0LG_1LD1RC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1800_21 : ~halts (TM_from_str "1RB---_1LC0LC_1LG1LD_1RE1RF_1RA0LE_0RB0RD_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1RG1RD_1LE1LF_1LA0RE_0LB0LD_0LF1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1800_22 : ~halts (TM_from_str "1RB---_1LC0LC_1RE1LD_0LB1LB_0LB1RF_0RG0LG_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LE1RD_0RB1RB_0RB1LF_0LG0RG_1LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1800_23 : ~halts (TM_from_str "1RB---_1LC0LD_0RE1LA_0LE1RE_1LB0RF_0LG0RG_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_0LE1RA_0RE1LE_1RB0LF_0RG0LG_1LC0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1800_24 : ~halts (TM_from_str "1RB---_1LC0LD_1RB1LB_0LC1LE_0RF0RB_1RG1RF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1LB1RB_0RC1RE_0LF0LB_1LG1LF_0LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
