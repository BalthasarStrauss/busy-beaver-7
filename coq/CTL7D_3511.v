(* CTL7D_3511.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3511) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3511_00 : ~halts (TM_from_str "1RB1LA_1LC0RA_---0LD_1RE0LG_1LF1RB_1LB1LD_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---0RD_1LE0RG_1RF1LB_1RB1RD_1RA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3511_01 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_0RA0LE_1LC1LF_0LG0RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_0LA0RE_1RC1RF_0RG0LF_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3511_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_0RA1RE_---1LF_0LG0LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_0LA1LE_---1RF_0RG0RG_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3511_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RB1LD_1LE1LF_1RB1LF_---0LG_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LB1RD_1RE1RF_1LB1RF_---0RG_1RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3511_04 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LE0LD_1LE0LG_1RF1LA_1LF1LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RE0RD_1RE0RG_1LF1RA_1RF1RB_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3511_05 : ~halts (TM_from_str "1RB1LA_1LC1LF_---1RD_1RB1RE_1LF1RG_1RC0LA_0LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RF_---1LD_1LB1LE_1RF1LG_1LC0RA_0RG0LF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3511_06 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RG1LD_0RB0LA_1RF0LC_1RC0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1LG1RD_0LB0RA_1LF0RC_1LC0LA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3511_07 : ~halts (TM_from_str "1RB1LA_1RC0LB_1LD1LE_1RG1LB_---1RF_0RC0RD_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RB_1RD1RE_1LG1RB_---1LF_0LC0LD_1LA0LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3511_08 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD0RD_0LE0LD_1RF0RG_0RA0RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD0LD_0RE0RD_1LF0LG_0LA0LC_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3511_09 : ~halts (TM_from_str "1RB1LA_1RC1LD_0LB1LA_---0LE_1RF0LF_0RG1LD_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_0RB1RA_---0RE_1LF0RF_0LG1RD_1RB1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3511_10 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LA1RE_---0LA_0RG0LF_1RD0RA_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RA1LE_---0RA_0LG0RF_1LD0LA_0LB1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3511_11 : ~halts (TM_from_str "1RB1LA_1RC1LE_0RD1RF_1LA1RF_0LA0LB_1RA1RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_0LD1LF_1RA1LF_0RA0RB_1LA1LG_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3511_12 : ~halts (TM_from_str "1RB1LB_0LC---_1RE0LD_1LC0LA_0RG1LF_1RD0LE_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC---_1LE0RD_1RC0RA_0LG1RF_1LD0RE_1LD0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3511_13 : ~halts (TM_from_str "1RB1LB_0LC0LB_0RE1LD_1RA0LA_1RF0RD_0RG---_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RB_0LE1RD_1LA0RA_1LF0LD_0LG---_0RE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3511_14 : ~halts (TM_from_str "1RB1LB_0LC1RG_1LD1LC_1RE1RG_0RF1RE_1RA0RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LG_1RD1RC_1LE1LG_0LF1LE_1LA0LC_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3511_15 : ~halts (TM_from_str "1RB1LB_0RC0LB_0RD---_1LE1RG_1LF0LE_1RA0LD_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RB_0LD---_1RE1LG_1RF0RE_1LA0RD_0LD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3511_16 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD1RE_1LB0LA_1RF0RD_1LA0RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD1LE_1RB0RA_1LF0LD_1RA0LG_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3511_17 : ~halts (TM_from_str "1RB1LB_0RC1RG_0RD1LF_1LE1LA_1LF0LD_1LA---_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LG_0LD1RF_1RE1RA_1RF0RD_1RA---_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3511_18 : ~halts (TM_from_str "1RB1LB_1LC0LB_0LD0RA_0RE---_1RF0RF_1RG1LF_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RB_0RD0LA_0LE---_1LF0LF_1LG1RF_1RB1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3511_19 : ~halts (TM_from_str "1RB1LB_1LC0LG_---0LD_1LE0LB_1RF1LE_1LA0RE_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RG_---0RD_1RE0RB_1LF1RE_1RA0LE_1LD1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3511_20 : ~halts (TM_from_str "1RB1LB_1LC0RD_1RD1RA_0LE1LD_1RF0LF_0RB1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LD_1LD1LA_0RE1RD_1LF0RF_0LB1RG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3511_21 : ~halts (TM_from_str "1RB1LB_1LC0RE_0LF0LD_1LA---_1LD1RB_1RG0LC_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_0RF0RD_1RA---_1RD1LB_1LG0RC_0LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3511_22 : ~halts (TM_from_str "1RB1LB_1LC0RF_1LA0LD_1LE---_0LC0LG_1RB0RG_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LF_1RA0RD_1RE---_0RC0RG_1LB0LG_0LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3511_23 : ~halts (TM_from_str "1RB1LB_1LC1LA_1RE0LD_1LA0LG_0LA0RF_0RC1RF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RA_1LE0RD_1RA0RG_0RA0LF_0LC1LF_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3511_24 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD0RF_1LE1RG_0LC0LB_1LE---_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD0LF_1RE1LG_0RC0RB_1RE---_0LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
