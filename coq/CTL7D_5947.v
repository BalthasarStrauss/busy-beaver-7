(* CTL7D_5947.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5947) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5947_00 : ~halts (TM_from_str "1RB---_1LC1LG_1LF0RD_1LE1RD_0LA1LB_1LG0RC_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_1RF0LD_1RE1LD_0RA1RB_1RG0LC_1LF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5947_01 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_0LF0RB_0RG1LD_0LG0LC_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_0RE1LD_0RF0LB_0LG1RD_0RG0RC_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5947_02 : ~halts (TM_from_str "1RB---_1LC1RB_1LG0RD_1RF0LE_0RF1LA_1RC0RB_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1RG0LD_1LF0RE_0LF1RA_1LC0LB_1RE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5947_03 : ~halts (TM_from_str "1RB---_1LC1RC_0RD1RB_1LE0RD_1LF1RD_0LD1LG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_0LD1LB_1RE0LD_1RF1LD_0RD1RG_0LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5947_04 : ~halts (TM_from_str "1RB---_1LC1RD_0LC1LD_1RE0LD_0RF1LE_0RB0RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RC1RD_1LE0RD_0LF1RE_0LB0LG_1LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5947_05 : ~halts (TM_from_str "1RB---_1LC1RE_0RF0LD_1LE0LD_0LF0LG_1RF0RA_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0LF0RD_1RE0RD_0RF0RG_1LF0LA_0RC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5947_06 : ~halts (TM_from_str "1RB---_1LC1RE_1RG0LD_0RD1LE_1RF0LG_0RC1RA_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LG0RD_0LD1RE_1LF0RG_0LC1LA_0LB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5947_07 : ~halts (TM_from_str "1RB---_1RC0LA_1LD0RB_1RC1LE_0RC1LF_1LG0LD_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RA_1RD0LB_1LC1RE_0LC1RF_1RG0RD_0RA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5947_08 : ~halts (TM_from_str "1RB---_1RC0LA_1LD0RB_1RC1LE_0RC1LF_1LG0LD_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RA_1RD0LB_1LC1RE_0LC1RF_1RG0RD_0RB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5947_09 : ~halts (TM_from_str "1RB---_1RC0LA_1RD0LB_1LE1RC_0LF0LE_1RF0LG_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RA_1LD0RB_1RE1LC_0RF0RE_1LF0RG_0LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5947_10 : ~halts (TM_from_str "1RB---_1RC0LC_1LD1RG_1LF1LE_0RC0LD_1LE0RE_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD1LG_1RF1RE_0LC0RD_1RE0LE_0LB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5947_11 : ~halts (TM_from_str "1RB---_1RC0LG_0RD1RB_1LE1LD_0LF0RG_0LA0LD_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0LD1LB_1RE1RD_0RF0LG_0RA0RD_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5947_12 : ~halts (TM_from_str "1RB---_1RC0LG_1LD1RC_1RE0LD_0RF1RA_0LC1RG_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD1LC_1LE0RD_0LF1LA_0RC1LG_0LE0LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5947_13 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0RB_1LE0RF_0RC0LF_0LB1LG_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD0LB_1RE0LF_0LC0RF_0RB1RG_0RD0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5947_14 : ~halts (TM_from_str "1RB---_1RC0RA_1RD1RB_1LE0RC_0LG0LF_0LE0LG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD1LB_1RE0LC_0RG0RF_0RE0RG_0LB1RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5947_15 : ~halts (TM_from_str "1RB---_1RC0RC_1RD0LF_0RE1RA_1LF0LA_1LB1LG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1LD0RF_0LE1LA_1RF0RA_1RB1RG_0LB0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5947_16 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0RC_1LG0RE_0LA1LF_1RC0RB_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD0LC_1RG0LE_0RA1RF_1LC0LB_0RD1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5947_17 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RB_0RB1LE_0LF0LA_1LF0LG_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD1LB_0LB1RE_0RF0RA_1RF0RG_0LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5947_18 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RA_0LE0LG_1RF1LF_0RB0LD_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LA_0RE0RG_1LF1RF_0LB0RD_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5947_19 : ~halts (TM_from_str "1RB---_1RC1LD_1LB1RC_1LG1LE_1RF0LB_0LA0RG_0LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1RB1LC_1RG1RE_1LF0RB_0RA0LG_0RF0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5947_20 : ~halts (TM_from_str "1RB---_1RC1RA_0RD0LF_0RE1LG_0LF1RB_1LB1LD_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_0LD0RF_0LE1RG_0RF1LB_1RB1RD_1LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5947_21 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LC0LD_1LA1RG_1RF---_1LA0LA_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RC0RD_1RA1LG_1LF---_1RA0RA_0LG0LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5947_22 : ~halts (TM_from_str "1RB0LB_1LC0LG_0LA0RD_1RE0RE_1LB0RF_0RD1LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RG_0RA0LD_1LE0LE_1RB0LF_0LD1RD_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5947_23 : ~halts (TM_from_str "1RB0LC_0RC0LF_1LD1LA_0RE0LB_1RF1RE_1LC1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RF_1RD1RA_0LE0RB_1LF1LE_1RC1RG_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5947_24 : ~halts (TM_from_str "1RB0LC_0RC0LF_1LD1RF_0LE0LD_0RB1LD_0RA1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RF_1RD1LF_0RE0RD_0LB1RD_0LA1LG_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
