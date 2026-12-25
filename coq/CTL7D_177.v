(* CTL7D_177.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 177) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_177_00 : ~halts (TM_from_str "1RB---_0LC0RC_1RF0LD_0RE1LC_1LB1RG_0LE0RA_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1LF0RD_0LE1RC_1RB1LG_0RE0LA_1LE1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_177_01 : ~halts (TM_from_str "1RB---_0LC0RC_1RF0LD_0RE1LC_1LB1RG_1RE0RA_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1LF0RD_0LE1RC_1RB1LG_1LE0LA_1LE1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_177_02 : ~halts (TM_from_str "1RB---_0LC0RD_0LG1LA_1LE1RD_1LF0LF_1RG0LB_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LD_0RG1RA_1RE1LD_1RF0RF_1LG0RB_1RE0LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_177_03 : ~halts (TM_from_str "1RB---_0LC0RD_1LD1LC_1RE0LG_1RG0LF_0LG1LF_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LD_1RD1RC_1LE0RG_1LG0RF_0RG1RF_1LA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_177_04 : ~halts (TM_from_str "1RB---_0LC0RE_0LD1LB_0LE0LD_1LA1RF_1LC1RG_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_0RD1RB_0RE0RD_1RA1LF_1RC1LG_0LF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_177_05 : ~halts (TM_from_str "1RB---_0LC0RE_1LD0LC_0RE0LB_0RF1RE_0RG1RC_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_1RD0RC_0LE0RB_0LF1LE_0LG1LC_1RB0LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_177_06 : ~halts (TM_from_str "1RB---_0LC0RE_1LD0RB_1RB0LG_0RF1RA_1LB1RD_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_1RD0LB_1LB0RG_0LF1LA_1RB1LD_1RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_177_07 : ~halts (TM_from_str "1RB---_0LC0RE_1RA0LD_1RE1LD_0RB0LF_0LG1LB_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_1LA0RD_1LE1RD_0LB0RF_0RG1RB_0LG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_177_08 : ~halts (TM_from_str "1RB---_0LC0RE_1RA1LD_1LB1LF_1RG0RF_1LB0LD_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_1LA1RD_1RB1RF_1LG0LF_1RB0RD_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_177_09 : ~halts (TM_from_str "1RB---_0LC0RE_1RG0LD_1LE0LB_1RF1RC_1LC1RE_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_1LG0RD_1RE0RB_1LF1LC_1RC1LE_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_177_10 : ~halts (TM_from_str "1RB---_0LC0RF_0LD1LB_0RE1LF_1LF0RF_1RG0LB_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0RD1RB_0LE1RF_1RF0LF_1LG0RB_1LD0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_177_11 : ~halts (TM_from_str "1RB---_0LC0RF_0LE1LD_0LC1LC_1RA0RG_1RG0LC_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0RE1RD_0RC1RC_1LA0LG_1LG0RC_0LA0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_177_12 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1LB_1LE1RD_0RD0LB_0RG0RA_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1RD1RB_1RE1LD_0LD0RB_0LG0LA_0LE1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_177_13 : ~halts (TM_from_str "1RB---_0LC0RG_0LE1RD_1LD0LC_1RF1LB_0RA0LB_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_0RE1LD_1RD0RC_1LF1RB_0LA0RB_0LE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_177_14 : ~halts (TM_from_str "1RB---_0LC0RG_0RE0LD_1LC0LF_0RF1RF_1LD0RA_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_0LE0RD_1RC0RF_0LF1LF_1RD0LA_1LE0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_177_15 : ~halts (TM_from_str "1RB---_0LC0RG_0RE0LD_1LC0LF_1RD1RF_1LD0RA_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_0LE0RD_1RC0RF_1LD1LF_1RD0LA_1LE0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_177_16 : ~halts (TM_from_str "1RB---_0LC0RG_1LD1LD_1RE0LC_0LF1LE_1RA0LD_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_1RD1RD_1LE0RC_0RF1RE_1LA0RD_1LF0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_177_17 : ~halts (TM_from_str "1RB---_0LC0RG_1RE1LD_0LB0RF_0LD1RG_0RA1LG_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_1LE1RD_0RB0LF_0RD1LG_0LA1RG_1RC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_177_18 : ~halts (TM_from_str "1RB---_0LC1LB_0LG1LD_1RE1LF_0RF1RA_1RB0RG_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_0RG1RD_1LE1RF_0LF1LA_1LB0LG_1LD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_177_19 : ~halts (TM_from_str "1RB---_0LC1LB_1RC1LD_0LE0LF_0LB0LE_1LA1RG_0RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_1LC1RD_0RE0RF_0RB0RE_1RA1LG_0LF1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_177_20 : ~halts (TM_from_str "1RB---_0LC1LC_1LD1LB_1LE1LC_0RF1RG_1RA1RE_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_1RD1RB_1RE1RC_0LF1LG_1LA1LE_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_177_21 : ~halts (TM_from_str "1RB---_0LC1LC_1LD1LB_1RE1RC_0RG1RF_1RC0RG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_1RD1RB_1LE1LC_0LG1LF_1LC0LG_1LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_177_22 : ~halts (TM_from_str "1RB---_0LC1LC_1RD1LB_0RE1RF_1RA1RD_0RG0LB_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_1LD1RB_0LE1LF_1LA1LD_0LG0RB_1LE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_177_23 : ~halts (TM_from_str "1RB---_0LC1LC_1RE0LD_1RC0LC_1RF0RG_1LB0RC_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_1LE0RD_1LC0RC_1LF0LG_1RB0LC_1LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_177_24 : ~halts (TM_from_str "1RB---_0LC1LE_1LA0LD_1LC0LE_1RG0RF_1LB0RE_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RE_1RA0RD_1RC0RE_1LG0LF_1RB0LE_1LE1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
