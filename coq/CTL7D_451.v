(* CTL7D_451.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 451) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_451_00 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RF_1RA0LA_1LA0LA_1RG---_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LF_1LA0RA_1RA0RA_1LG---_0RA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_451_01 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RG_0RE0LE_1LA0LF_1LE0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LG_0LE0RE_1RA0RF_1RE0RC_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_451_02 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1RB_1LG1LA_1LB0LF_0RA1RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD1LB_1RG1RA_1RB0RF_0LA1LD_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_451_03 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1RF_1LE1LE_1LA0LD_1RG0RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD1LF_1RE1RE_1RA0RD_1LG0LB_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_451_04 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0LG_1LA0RF_1LA0LA_0RG---_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0RG_1RA0LF_1RA0RA_0LG---_0RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_451_05 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0LG_1LA1RF_1LA0LA_0RG---_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0RG_1RA1LF_1RA0RA_0LG---_0RC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_451_06 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RD_1LA1RG_1LA0LF_1LE1LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LD_1RA1LG_1RA0RF_1RE1RE_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_451_07 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RG_1LA1RF_1LA0LA_1LD1RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LG_1RA1LF_1RA0RA_1RD1LC_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_451_08 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RG_1LA1RF_1LA0LA_1RC0RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LG_1RA1LF_1RA0RA_1LC0LC_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_451_09 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1RC_1LA0RF_1LA0LA_0RG---_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD1LC_1RA0LF_1RA0RA_0LG---_0RE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_451_10 : ~halts (TM_from_str "1RB0LE_1RC0RC_0LD1RB_1RE1LA_1RF0LE_1LD0RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LC_0RD1LB_1LE1RA_1LF0RE_1RD0LG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_451_11 : ~halts (TM_from_str "1RB0LE_1RC0RC_1LD0RE_1RG1LA_1RF0LD_0LG---_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LC_1RD0LE_1LG1RA_1LF0RD_0RG---_1LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_451_12 : ~halts (TM_from_str "1RB0LE_1RC0RD_0LB---_1LE1RG_1LF1LD_1LA1LC_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_0RB---_1RE1LG_1RF1RD_1RA1RC_0LB0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_451_13 : ~halts (TM_from_str "1RB0LE_1RC0RD_0RD1RG_1LE1RB_1LF0LF_0LB0RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_0LD1LG_1RE1LB_1RF0RF_0RB0LA_---1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_451_14 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LB0RF_1RA1LE_0LD0LE_1RC0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RB0LF_1LA1RE_0RD0RE_1LC0LG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_451_15 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LB1RB_1RF1LE_1LA0LA_---0RG_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RB1LB_1LF1RE_1RA0RA_---0LG_1LB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_451_16 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD1LC_1RB1LA_0LF0LC_0RC1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD1RC_1LB1RA_0RF0RC_0LC1RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_451_17 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD0RD_1RC0RA_1LF1LG_1LB1LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LE_1RD0LD_1LC0LA_1RF1RG_1RB1RE_0RF---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_451_18 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_0RE1LA_1RA0LA_0RG1RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LA_0LE1RA_1LA0RA_0LG1LE_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_451_19 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RG_1LE1LD_1LF0RE_1LA0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1LG_1RE1RD_1RF0LE_1RA0LA_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_451_20 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0LD_1LA1RG_1LA0LA_1RB0RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0RD_1RA1LG_1RA0RA_1LB0LC_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_451_21 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0RG_1LE1RA_0LG1LA_1RC---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0LG_1RE1LA_0RG1RA_1LC---_0RA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_451_22 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RC_1LA0RE_1LA0LA_1RB0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1LC_1RA0LE_1RA0RA_1LB0LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_451_23 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RB_1LB1LE_0LD1LF_1LG---_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LB_1RB1RE_0RD1RF_1RG---_0RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_451_24 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD---_0RE1LD_0LF0LE_1LA1LA_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD---_0LE1RD_0RF0RE_1RA1RA_1LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
