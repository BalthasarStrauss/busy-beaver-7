(* CTL7D_361.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 361) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_361_00 : ~halts (TM_from_str "1RB---_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RG1LE_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LG1RE_0RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_361_01 : ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_1LC0LC_1RA0RC_1LD1RG_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LE0RD_1RC0RC_1LA0LC_1RD1LG_0LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_361_02 : ~halts (TM_from_str "1RB---_1LC1RG_0LD0LC_1LE1LD_1RF1LC_0RB1RF_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RD0RC_1RE1RD_1LF1RC_0LB1LF_1LA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_361_03 : ~halts (TM_from_str "1RB---_1LC1RG_0LD1LD_0RE0LC_0LF1LB_0RA0LF_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RD1RD_0LE0RC_0RF1RB_0LA0RF_1LB0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_361_04 : ~halts (TM_from_str "1RB---_1LC1RG_0RA1LD_1LE1LB_1LF1LE_1RD0LC_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0LA1RD_1RE1RB_1RF1RE_1LD0RC_1LD0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_361_05 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LC_0LE0LF_1RE0RB_1RG0LD_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RC_0RE0RF_1LE0LB_1LG0RD_1LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_361_06 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LD_0LE0LC_1RE0RF_1LC1RA_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RD_0RE0RC_1LE0LF_1RC1LA_1LF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_361_07 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LD_0LE0LC_1RF0LC_1RF0RB_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RD_0RE0RC_1LF0RC_1LF0LB_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_361_08 : ~halts (TM_from_str "1RB---_1LC1RG_1LF0LD_0LE1LG_1LC0RF_1RE1LA_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RF0RD_0RE1RG_1RC0LF_1LE1RA_1LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_361_09 : ~halts (TM_from_str "1RB---_1LC1RG_1RD0LC_1LE0RF_0LF0LE_1LC1RG_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LD0RC_1RE0LF_0RF0RE_1RC1LG_1LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_361_10 : ~halts (TM_from_str "1RB---_1LC1RG_1RD0LC_1LE1RF_0LF0LE_0RB0LB_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LD0RC_1RE1LF_0RF0RE_0LB0RB_1LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_361_11 : ~halts (TM_from_str "1RB---_1LC1RG_1RE0LD_1LC0LE_1LD0RF_1RE1RA_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LE0RD_1RC0RE_1RD0LF_1LE1LA_0LC1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_361_12 : ~halts (TM_from_str "1RB---_1LC1RG_1RF0LD_0LE0LC_0LC1LE_0RB0RE_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LF0RD_0RE0RC_0RC1RE_0LB0LE_1LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_361_13 : ~halts (TM_from_str "1RB---_1RC---_1LD1RG_1LE0LE_1RF0LD_0RA0RD_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC---_1RD1LG_1RE0RE_1LF0RD_0LA0LD_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_361_14 : ~halts (TM_from_str "1RB---_1RC0LA_1RD1RB_0LE0RG_1LG0LF_0LG1LE_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RA_1LD1LB_0RE0LG_1RG0RF_0RG1RE_0LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_361_15 : ~halts (TM_from_str "1RB---_1RC0LB_1LC0LD_0LE0LB_1RF0LE_1RE1RG_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1RC0RD_0RE0RB_1LF0RE_1LE1LG_0LB0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_361_16 : ~halts (TM_from_str "1RB---_1RC0LB_1LD0LD_0RE0LC_1LB1LF_1RG1RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1RD0RD_0LE0RC_1RB1RF_1LG1LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_361_17 : ~halts (TM_from_str "1RB---_1RC0LB_1RD0RG_0RE0RB_1LF1RF_0LF1LB_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1LD0LG_0LE0LB_1RF1LF_0RF1RB_1LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_361_18 : ~halts (TM_from_str "1RB---_1RC0LB_1RD1RA_1LE0RE_1RG0LF_1LB0RD_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1LD1LA_1RE0LE_1LG0RF_1RB0LD_1LF0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_361_19 : ~halts (TM_from_str "1RB---_1RC0LC_1RD0RA_0LE0LF_1LB1LD_1RG0LG_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1LD0LA_0RE0RF_1RB1RD_1LG0RG_1LD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_361_20 : ~halts (TM_from_str "1RB---_1RC0LC_1RD1RC_1LE1RG_1RB0LF_1LC0LE_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1LD1LC_1RE1LG_1LB0RF_1RC0RE_0RG0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_361_21 : ~halts (TM_from_str "1RB---_1RC0LC_1RD1RC_1LE1RG_1RF0LF_1LC0LE_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1LD1LC_1RE1LG_1LF0RF_1RC0RE_0RG0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_361_22 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RG_0RF1LE_1LB1LF_0RF0LA_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LG_0LF1RE_1RB1RF_0LF0RA_1LB1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_361_23 : ~halts (TM_from_str "1RB---_1RC0LD_1LD1LE_1RF0LC_1RC1RB_0RC0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD1RE_1LF0RC_1LC1LB_0LC0LG_1LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_361_24 : ~halts (TM_from_str "1RB---_1RC0LD_1LD1RG_1RG0LE_1LB0LF_1LE1LB_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD1LG_1LG0RE_1RB0RF_1RE1RB_0LB1LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
