(* CTL7D_048.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 48) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_00 : ~halts (TM_from_str "1RB0LD_1RC---_1LD0RG_1LE0LA_1RF1LC_1RC0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RD0LG_1RE0RA_1LF1RC_1LC0LG_1LF0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_01 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0RB_1LE0LF_0LG0LA_0RG1LE_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1LD0LB_1RE0RF_0RG0RA_0LG1RE_0RC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_02 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0RB_1LE0LF_0LG0LA_0RG1LE_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1LD0LB_1RE0RF_0RG0RA_0LG1RE_1RF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_03 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0RB_1LE0LF_0LG0LA_0RG1LE_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1LD0LB_1RE0RF_0RG0RA_0LG1RE_1LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_04 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0RB_1LE0LF_0LG0LA_1RD1LE_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1LD0LB_1RE0RF_0RG0RA_1LD1RE_0RC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_05 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0RB_1LE0LF_0LG0LA_1RD1LE_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1LD0LB_1RE0RF_0RG0RA_1LD1RE_0RF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_06 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0RB_1LE1LF_0LG0LA_0LA0RA_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1LD0LB_1RE1RF_0RG0RA_0RA0LA_0RC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_07 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0RB_1LE1LF_0LG0LA_0LA0RA_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1LD0LB_1RE1RF_0RG0RA_0RA0LA_1LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_08 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0RB_1LE1LF_0LG0LA_0RG0RA_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1LD0LB_1RE1RF_0RG0RA_0LG0LA_0RC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_09 : ~halts (TM_from_str "1RB0LD_1RC---_1RD1RG_1LE0LE_1RF0LA_0RC0RE_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1LD1LG_1RE0RE_1LF0RA_0LC0LE_1LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_10 : ~halts (TM_from_str "1RB0LD_1RC---_1RD1RG_1LE0LE_1RF0LA_0RC1LC_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1LD1LG_1RE0RE_1LF0RA_0LC1RC_1LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_11 : ~halts (TM_from_str "1RB0LD_1RC---_1RD1RG_1LE0LE_1RF0LA_0RC1LF_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1LD1LG_1RE0RE_1LF0RA_0LC1RF_1LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_12 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LA0LF_1LE1LC_0RF1RB_0LA0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1RA0RF_1RE1RC_0LF1LB_0RA0LG_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_13 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LA0RE_1RE1RC_1LB0RF_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1RA0LE_1LE1LC_1RB0LF_1LG1RF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_14 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LD---_1LD0LE_1RF1LE_0RG0RD_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1RD---_1RD0RE_1LF1RE_0LG0LD_1LB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_048_15 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LA---_0RE1LA_1RF1RG_1LD0RD_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_1RA---_0LE1RA_1LF1LG_1RD0LD_1LE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_048_16 : ~halts (TM_from_str "1RB0LD_1RC0LD_0LA0RE_0LG1LC_1RF---_0RG0RB_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RD_0RA0LE_0RG1RC_1LF---_0LG0LB_1RE1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_17 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA0LD_0LE1LC_0LA1RF_0RE0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_1RA0RD_0RE1RC_0RA1LF_0LE0LG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_18 : ~halts (TM_from_str "1RB0LD_1RC0LF_0RD1RA_1RE1LA_0LD0RG_1RC1LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_0LD1LA_1LE1RA_0RD0LG_1LC1RD_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_19 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RG_0RF0LE_0LD0LB_0RC1RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA0LG_0LF0RE_0RD0RB_0LC1LA_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_20 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA1RE_1LD1LB_1RA0RF_1LB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA1LE_1RD1RB_1LA0LF_1RB1LG_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_21 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RA_1RA0LE_1LF---_0LC1LF_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA0LA_1LA0RE_1RF---_0RC1RF_0LC1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_22 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RA_1RA0LE_1LF---_0LC1LF_1LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA0LA_1LA0RE_1RF---_0RC1RF_1RB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_23 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RA_1RA0LE_1LF---_0LC1LF_1RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA0LA_1LA0RE_1RF---_0RC1RF_1LG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_048_24 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LC1LA_1LE0RG_0LB1LF_0LE---_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_0RC1RA_1RE0LG_0RB1RF_0RE---_1LD1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
