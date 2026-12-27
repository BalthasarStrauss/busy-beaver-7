(* CTL7D_5972.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5972) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5972_00 : ~halts (TM_from_str "1RB---_0LC0LE_1LB1RD_1LC0RD_1LA0LF_1RF1LG_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_1RB1LD_1RC0LD_1RA0RF_1LF1RG_0LC0LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5972_01 : ~halts (TM_from_str "1RB---_0LC0RC_1LD1RC_1LF0LE_0RE0RC_1LG0LD_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1RD1LC_1RF0RE_0LE0LC_1RG0RD_1RA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5972_02 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LB_1RD0RA_0RG1RF_1LC0RE_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_0RD1RB_1LD0LA_0LG1LF_1RC0LE_1LF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5972_03 : ~halts (TM_from_str "1RB---_0LC1RG_1RG1RD_1LE1RC_0LG1LF_0RC0LE_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_1LG1LD_1RE1LC_0RG1RF_0LC0RE_1LB0LA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5972_04 : ~halts (TM_from_str "1RB---_0RC0LB_0RD1LF_1RE0RB_1LF0LE_1LD1LG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RB_0LD1RF_1LE0LB_1RF0RE_1RD1RG_0RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5972_05 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0RF_1LE1RF_0LG0LA_0RB0RE_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RD0LF_1RE1LF_0RG0RA_0LB0LE_0RD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5972_06 : ~halts (TM_from_str "1RB---_0RC0LE_0RD0RF_0RE0LG_1LF1RE_1LA1LD_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0LD0LF_0LE0RG_1RF1LE_1RA1RD_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5972_07 : ~halts (TM_from_str "1RB---_0RC0LE_1LB1RD_1RC0RA_1LB1LF_0LG1LB_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RB1LD_1LC0LA_1RB1RF_0RG1RB_1LA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5972_08 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1RA_1LB1RC_0LE0LF_1LB0LG_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD1LA_1RB1LC_0RE0RF_1RB0RG_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5972_09 : ~halts (TM_from_str "1RB---_0RC0LG_0LD0LB_1LE1LD_1LG0RF_0RD1RF_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_0RD0RB_1RE1RD_1RG0LF_0LD1LF_0RA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5972_10 : ~halts (TM_from_str "1RB---_0RC0RB_0RD0LF_1LE0RF_0LE0RA_0LG---_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD0RF_1RE0LF_0RE0LA_0RG---_1RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5972_11 : ~halts (TM_from_str "1RB---_0RC0RB_0RD0LF_1LE0RF_0LE1RA_0LG---_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD0RF_1RE0LF_0RE1LA_0RG---_1RG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5972_12 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RA_1RE0RG_1LF1RD_1RC0LF_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0LA_1LE0LG_1RF1LD_1LC0RF_1LD0RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5972_13 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RC_0LE0LG_0LA1LF_1LB0LD_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD1LC_0RE0RG_0RA1RF_1RB0RD_1RF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5972_14 : ~halts (TM_from_str "1RB---_0RC0RD_1LA0RB_0RE0RC_1LE1LF_1LG1LA_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RA0LB_0LE0LC_1RE1RF_1RG1RA_0RG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5972_15 : ~halts (TM_from_str "1RB---_0RC0RE_1LD---_0LD1RA_1LE0RF_0RB1RG_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD---_0RD1LA_1RE0LF_0LB1LG_0LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5972_16 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1RE_1LC0RE_1LG0RF_0RE0RB_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1LE_1RC0LE_1RG0LF_0LE0LB_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5972_17 : ~halts (TM_from_str "1RB---_0RC0RF_0RD1LA_1LE---_0LE1RA_1LF0RG_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_0LD1RA_1RE---_0RE1LA_1RF0LG_1LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5972_18 : ~halts (TM_from_str "1RB---_0RC0RF_1LC0RD_1LF0RE_1LE1LA_1LG0RB_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RC0LD_1RF0LE_1RE1RA_1RG0LB_0RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5972_19 : ~halts (TM_from_str "1RB---_0RC1LE_1LB0RD_1LA1RG_1LD1LF_1RC0LB_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1RB0LD_1RA1LG_1RD1RF_1LC0RB_1RB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5972_20 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RC_0RD1LB_0LF0LD_0LG0LA_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1RD1LC_0LD1RB_0RF0RD_0RG0RA_0LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5972_21 : ~halts (TM_from_str "1RB---_0RC1LF_0RD1RD_1LE0RG_0LA0LF_0LB0LD_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_0LD1LD_1RE0LG_0RA0RF_0RB0RD_1RB0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5972_22 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0RE_0LD1RB_1RF0RC_0RB0LB_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1RD0LE_0RD1LB_1LF0LC_0LB0RB_1RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5972_23 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1LG_0LE1RB_0RA0LF_1LB0LC_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RD1RG_0RE1LB_0LA0RF_1RB0RC_1LD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5972_24 : ~halts (TM_from_str "1RB---_0RC1RG_1RD1RA_1LE0LE_0LF0LD_0RG1LD_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1LD1LA_1RE0RE_0RF0RD_0LG1RD_0LB0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
