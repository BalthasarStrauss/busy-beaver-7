(* CTL7D_1208.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1208) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1208_00 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD1RF_1LE1RB_0LA1LD_1RG0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD1LF_1RE1LB_0RA1RD_1LG0LE_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1208_01 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD1RF_1RE0LD_1LA0LE_1RG---_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD1LF_1LE0RD_1RA0RE_1LG---_0RC0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1208_02 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1RC_1LA0RE_0RF0LA_0LD1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD1LC_1RA0LE_0LF0RA_0RD1LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1208_03 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RB_1LE0LD_1LF1LG_1LA1RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LB_1RD0LB_1RE0RD_1RF1RG_1RA1LD_0RC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1208_04 : ~halts (TM_from_str "1RB0LE_1RC0RC_1LD0RA_0LF0LA_1RC1LE_---0LG_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LC_1RD0LA_0RF0RA_1LC1RE_---0RG_0RB0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1208_05 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1LF_1RE0RA_1LA0LE_---1RG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LC_1LD1RF_1LE0LA_1RA0RE_---1LG_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1208_06 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD0RG_1RB1LA_1RF0LC_1LD---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD0LG_1LB1RA_1LF0RC_1RD---_0RA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1208_07 : ~halts (TM_from_str "1RB0LE_1RC0RF_0LD0RA_1RE1RD_1LA1LC_0RG---_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_0RD0LA_1LE1LD_1RA1RC_0LG---_1RB1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1208_08 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1LG_1RA1LA_1LA0LA_1RB0RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1RG_1LA1RA_1RA0RA_1LB0LC_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1208_09 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0RG_1RE0RA_1LA0LE_1RD---_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0LG_1LE0LA_1RA0RE_1LD---_0LB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1208_10 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD---_1LE1LD_1LF1RE_1LA0LF_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD---_1RE1RD_1RF1LE_1RA0RF_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1208_11 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1RE_0LC---_1LA0RF_1LD0LE_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD1LE_0RC---_1RA0LF_1RD0RE_1LB0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1208_12 : ~halts (TM_from_str "1RB0LE_1RC1LG_1LD0RF_0RA1LA_0LD0LA_0RC1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RG_1RD0LF_0LA1RA_0RD0RA_0LC1LD_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1208_13 : ~halts (TM_from_str "1RB0LE_1RC1RB_0RD1RF_1LD1RA_1RC0LA_0RE1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_0LD1LF_1RD1LA_1LC0RA_0LE1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1208_14 : ~halts (TM_from_str "1RB0LE_1RC1RC_1LD0LF_1LE1LD_1RF0LC_0RA1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LC_1RD0RF_1RE1RD_1LF0RC_0LA1RG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1208_15 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD1RG_1LA1RA_1RA0LF_1RA1LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_0LD1LG_1RA1LA_1LA0RF_1LA1RE_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1208_16 : ~halts (TM_from_str "1RB0LE_1RC1RE_1RD1LA_1LC0RA_0LC0RF_1RG---_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LE_1LD1RA_1RC0LA_0RC0LF_1LG---_---0LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1208_17 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD---_0LD1LA_1RD0LA_1LF0RG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD---_0RD1RA_1LD0RA_1RF0LG_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1208_18 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0LB_1LE1LE_1LA0LD_0RA0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0RB_1RE1RE_1RA0RD_0LA0LG_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1208_19 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RE_0RE1LA_0LF1RC_0RA1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD0LE_0LE1RA_0RF1LC_0LA1RF_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1208_20 : ~halts (TM_from_str "1RB0LF_0LC---_1LD0RB_1RE1LD_0RG1LA_1RE0LE_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC---_1RD0LB_1LE1RD_0LG1RA_1LE0RE_1RC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1208_21 : ~halts (TM_from_str "1RB0LF_0LC1LD_---1RD_1RE1LG_1RF0RA_1LD0RC_0RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RD_---1LD_1LE1RG_1LF0LA_1RD0LC_0LE1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1208_22 : ~halts (TM_from_str "1RB0LF_0LC1RB_1LA0RD_1RE1LF_1RF1RF_1LC0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LB_1RA0LD_1LE1RF_1LF1LF_1RC0RG_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1208_23 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD1RA_1RE1RB_1LF0LG_1LA1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_0LD1LA_1LE1LB_1RF0RG_1RA1RE_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1208_24 : ~halts (TM_from_str "1RB0LF_0RC0RE_1RD0RE_0LC---_1LF1RB_1LG1LE_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_1LD0LE_0RC---_1RF1LB_1RG1RE_1RA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
