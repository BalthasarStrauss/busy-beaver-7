(* CTL7D_1183.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1183) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1183_00 : ~halts (TM_from_str "1RB1LF_0RC---_0RD1RG_1RE1RB_1LF1RE_0LA1LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_0LD1LG_1LE1LB_1RF1LE_0RA1RG_1LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1183_01 : ~halts (TM_from_str "1RB1LF_0RC---_1LD0LF_1RE0LG_0LA0RD_1RA0LC_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1RD0RF_1LE0RG_0RA0LD_1LA0RC_1RD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1183_02 : ~halts (TM_from_str "1RB1LF_0RC---_1LD0LF_1RE0LG_0LA0RD_1RA0LC_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1RD0RF_1LE0RG_0RA0LD_1LA0RC_1RD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1183_03 : ~halts (TM_from_str "1RB1LF_0RC---_1LD0LF_1RE1LG_0LA0RD_1RA0LC_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1RD0RF_1LE1RG_0RA0LD_1LA0RC_0LF1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1183_04 : ~halts (TM_from_str "1RB1LF_0RC---_1LD0RG_1LE0LC_0LF1LD_1LB1RC_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1RD0LG_1RE0RC_0RF1RD_1RB1LC_1LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1183_05 : ~halts (TM_from_str "1RB1LF_0RC---_1LD1LC_1LE1RD_1RF0LC_1RA0RG_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1RD1RC_1RE1LD_1LF0RC_1LA0LG_0LE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1183_06 : ~halts (TM_from_str "1RB1LF_0RC---_1LD1RA_1LE1LD_1RE0LA_1RG0LF_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1RD1LA_1RE1RD_1LE0RA_1LG0RF_1LC0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1183_07 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0LA_0RE0LA_1LF0RG_1LG0LD_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1LD0RA_0LE0RA_1RF0LG_1RG0RD_0RA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1183_08 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0LE_1RE1LG_0LA0LG_0LC0LG_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1LD0RE_1LE1RG_0RA0RG_0RC0RG_0RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1183_09 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0RF_0RE1LG_1LF1RE_1LC0LD_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1LD0LF_0LE1RG_1RF1LE_1RC0RD_1RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1183_10 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0RF_1LE1RG_0LA0LE_1LD1RC_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1LD0LF_1RE1LG_0RA0RE_1RD1LC_0LA0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1183_11 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1LD_1RE0LC_0LA0RA_0RB0LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1LD1RD_1LE0RC_0RA0LA_0LB0RG_0RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1183_12 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1LG_1RE1RC_1LF1RA_0LA0LF_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1LD1RG_1LE1LC_1RF1LA_0RA0RF_0RF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1183_13 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1RE_1LE0RF_0LD1LF_0LA0RG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1LD1LE_1RE0LF_0RD1RF_0RA0LG_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1183_14 : ~halts (TM_from_str "1RB1LF_0RC0LA_1LD0RB_1LE0LE_0LA0LF_1LG---_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RA_1RD0LB_1RE0RE_0RA0RF_1RG---_0RB1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1183_15 : ~halts (TM_from_str "1RB1LF_0RC0LA_1LD0RB_1LE0LE_0LA0LF_1LG---_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RA_1RD0LB_1RE0RE_0RA0RF_1RG---_1RD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1183_16 : ~halts (TM_from_str "1RB1LF_0RC0LA_1LD1RE_1LE0LC_1LB0LF_0RC0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RA_1RD1LE_1RE0RC_1RB0RF_0LC0LG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1183_18 : ~halts (TM_from_str "1RB1LF_0RC0LA_1RD1RF_1RE0RG_1LA1LA_0RB0LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RA_1LD1LF_1LE0LG_1RA1RA_0LB0RE_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1183_19 : ~halts (TM_from_str "1RB1LF_0RC0LB_0RD---_1RE0RE_1LA1RB_1RG1LD_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RB_0LD---_1LE0LE_1RA1LB_1LG1RD_1RE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1183_20 : ~halts (TM_from_str "1RB1LF_0RC0LB_0RD---_1RE0RE_1LA1RB_1RG1LE_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RB_0LD---_1LE0LE_1RA1LB_1LG1RE_1RE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1183_21 : ~halts (TM_from_str "1RB1LF_0RC0LB_0RD---_1RE0RE_1LA1RB_1RG1LF_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RB_0LD---_1LE0LE_1RA1LB_1LG1RF_1RE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1183_22 : ~halts (TM_from_str "1RB1LF_0RC0LB_1RD---_1RE1RE_1LF0RA_1RE1LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RB_1LD---_1LE1LE_1RF0LA_1LE1RG_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1183_23 : ~halts (TM_from_str "1RB1LF_0RC0LB_1RD0LF_0RE---_1RF1RG_1LF1LA_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RB_1LD0RF_0LE---_1LF1LG_1RF1RA_0LC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1183_24 : ~halts (TM_from_str "1RB1LF_0RC0LC_0LD1RA_1LE1LC_1LB0LB_0LG0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RC_0RD1LA_1RE1RC_1RB0RB_0RG0RA_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
