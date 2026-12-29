(* CTL7D_6716.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6716) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6716_00 : ~halts (TM_from_str "1RB---_1LC0LE_1LC0LD_1RD1LE_1RC0LF_0LE1RG_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RC0RD_1LD1RE_1LC0RF_0RE1LG_0LG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6716_01 : ~halts (TM_from_str "1RB---_1LC0LF_0LC1RD_1LE0RB_0RG1LF_1LA1RG_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0RC1LD_1RE0LB_0LG1RF_1RA1LG_0LD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6716_02 : ~halts (TM_from_str "1RB---_1LC0LF_0LG0RD_0RA1RE_1LB0RC_0LE1RF_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0RG0LD_0LA1LE_1RB0LC_0RE1LF_1LB0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6716_03 : ~halts (TM_from_str "1RB---_1LC0LF_1LC0LD_1RE1LF_0RE1RA_1RC0LG_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1RC0RD_1LE1RF_0LE1LA_1LC0RG_0RF1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6716_04 : ~halts (TM_from_str "1RB---_1LC0LF_1LE1RD_0RD0RB_0RG1LF_1LA1RG_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1RE1LD_0LD0LB_0LG1RF_1RA1LG_0RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6716_05 : ~halts (TM_from_str "1RB---_1LC0LG_1LC0LD_1RE1LF_0RE1RA_1RC0LG_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1RC0RD_1LE1RF_0LE1LA_1LC0RG_0RF0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6716_06 : ~halts (TM_from_str "1RB---_1LC0LG_1RF0LD_1LE1LE_0LC0RB_1RG0RE_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LF0RD_1RE1RE_0RC0LB_1LG0LE_1LA0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6716_07 : ~halts (TM_from_str "1RB---_1LC0RE_0LG0LD_1RA0LB_0RF0LF_1LF0RG_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RG0RD_1LA0RB_0LF0RF_1RF0LG_1LE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6716_08 : ~halts (TM_from_str "1RB---_1LC0RE_0LG1RD_1RE0LD_1LF0LG_0RB1LA_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RG1LD_1LE0RD_1RF0RG_0LB1RA_1LF1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6716_09 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0LD_0RB1LA_1RD1LG_1LD0LE_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RE0RD_0LB1RA_1LD1RG_1RD0RE_1LF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6716_10 : ~halts (TM_from_str "1RB---_1LC0RF_0RD1LD_1LE0LE_1RC0LF_0RG0LE_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LD1RD_1RE0RE_1LC0RF_0LG0RE_0LA0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6716_11 : ~halts (TM_from_str "1RB---_1LC0RG_0LE1LD_1LC0LE_0LF0LB_1RF1RG_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RE1RD_1RC0RE_0RF0RB_1LF1LG_0LA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6716_12 : ~halts (TM_from_str "1RB---_1LC0RG_0LE1LD_1LC0LG_0LF0LB_1RF1RG_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RE1RD_1RC0RG_0RF0RB_1LF1LG_0LA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6716_13 : ~halts (TM_from_str "1RB---_1LC0RG_0LE1LD_1LC1RB_1RF0LD_0RB---_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RE1RD_1RC1LB_1LF0RD_0LB---_0LA1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6716_14 : ~halts (TM_from_str "1RB---_1LC0RG_0LF1LD_0LE1RB_0RB1RB_1RE0LD_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RF1RD_0RE1LB_0LB1LB_1LE0RD_0LA1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6716_15 : ~halts (TM_from_str "1RB---_1LC0RG_1RF0LD_0LE1LC_0LB1RA_1RD1RC_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LF0RD_0RE1RC_0RB1LA_1LD1LC_0LC0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6716_16 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1RD_0LE1LD_0LC0LF_1LB1RG_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LF1LD_0RE1RD_0RC0RF_1RB1LG_0LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6716_17 : ~halts (TM_from_str "1RB---_1LC1LE_1RE0LD_1RA1LB_1RF1RC_0RD1RG_0RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1LE0RD_1LA1RB_1LF1LC_0LD1LG_0LC0LC") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6716_18 : ~halts (TM_from_str "1RB---_1LC1RB_1LE0RD_1RB0RB_0LF1LF_1RC0LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1RE0LD_1LB0LB_0RF1RF_1LC0RG_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6716_19 : ~halts (TM_from_str "1RB---_1LC1RB_1RE1LD_1LB0LB_1LC1RF_0LD0RG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1LE1RD_1RB0RB_1RC1LF_0RD0LG_0LA0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6716_20 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_0RD0RB_0LE1LF_1RG0LF_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE1RA_0LD0LB_0RE1RF_1LG0RF_1RE0RC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6716_21 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_1LD0RB_0LE1LF_1RG0LF_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE1RA_1RD0LB_0RE1RF_1LG0RF_1RC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6716_22 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_1LD0RB_0RF0RC_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE1RA_1RD0LB_0LF0LC_0RF1RG_0RA0RG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6716_23 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_1LD0RB_1RB0LF_1RC1LG_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE1RA_1RD0LB_1LB0RF_1LC1RG_0RE0RG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6716_24 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1RD_0RG1LE_1LF0LB_1RG0RE_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE1LD_0LG1RE_1RF0RB_1LG0LE_1LE0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
