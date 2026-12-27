(* CTL7D_3086.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3086) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3086_00 : ~halts (TM_from_str "1RB1LB_0RC0LA_1RD1RA_1RE0RD_1LF0LE_---1LG_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1LD1LA_1LE0LD_1RF0RE_---1RG_1LB1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3086_01 : ~halts (TM_from_str "1RB1LB_0RC0LE_1LD0RA_1LE---_0LF0LD_0LG0LC_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RE_1RD0LA_1RE---_0RF0RD_0RG0RC_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3086_02 : ~halts (TM_from_str "1RB1LB_0RC0LF_0LC1RD_1RE0RF_1LA1RG_1LB0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RF_0RC1LD_1LE0LF_1RA1LG_1RB0RA_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3086_03 : ~halts (TM_from_str "1RB1LB_0RC0LG_1LD---_1RE0RF_1LF0RD_1RA0LE_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RG_1RD---_1LE0LF_1RF0LD_1LA0RE_0LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3086_04 : ~halts (TM_from_str "1RB1LB_1LB0LC_0LD1LC_1RE---_1RF0RE_1RG0LA_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RB0RC_0RD1RC_1LE---_1LF0LE_1LG0RA_0RC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3086_05 : ~halts (TM_from_str "1RB1LB_1LC---_0RD0LD_1LE0RF_1LF0RA_1RG0LA_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC---_0LD0RD_1RE0LF_1RF0LA_1LG0RA_1RA1LD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3086_06 : ~halts (TM_from_str "1RB1LB_1LC---_1RD1LD_0RA1RE_0RD0RF_1LD0LG_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC---_1LD1RD_0LA1LE_0LD0LF_1RD0RG_1RF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3086_07 : ~halts (TM_from_str "1RB1LB_1LC0LE_---0LD_1RD0RE_1LF0RG_0LA1LB_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RE_---0RD_1LD0LE_1RF0LG_0RA1RB_0RA1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3086_08 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LA0RA_1RD1RE_1RC1LF_0LG0LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LD_1RA0LA_1LD1LE_1LC1RF_0RG0RF_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3086_09 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LA1LD_0LC---_0RF0RG_0RA0LB_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_1RA1RD_0RC---_0LF0LG_0LA0RB_0RC1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3086_10 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LA1LD_0LC0LG_0RF0RD_0RA0LB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_1RA1RD_0RC0RG_0LF0LD_0LA0RB_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3086_11 : ~halts (TM_from_str "1RB1LB_1LC0RF_1LA1LD_1LE0RE_0LC1RB_1RG1RC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LF_1RA1RD_1RE0LE_0RC1LB_1LG1LC_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3086_12 : ~halts (TM_from_str "1RB1LB_1LC0RG_1RA1LD_1RE1LG_0RD0LF_---1LE_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LG_1LA1RD_1LE1RG_0LD0RF_---1RE_0LA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3086_13 : ~halts (TM_from_str "1RB1LB_1LC1RE_1LF0LD_1LA1LG_0LE0RF_1RA0LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_1RF0RD_1RA1RG_0RE0LF_1LA0RC_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3086_14 : ~halts (TM_from_str "1RB1LB_1RC0LA_1LD1RG_1RE1LE_0LB1RF_0RB1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1RD1LG_1LE1RE_0RB1LF_0LB1LA_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3086_15 : ~halts (TM_from_str "1RB1LB_1RC0LB_1RD---_0RE1LE_1LF0LG_1LA1LA_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RB_1LD---_0LE1RE_1RF0RG_1RA1RA_0LD1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3086_16 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD0RA_0LA1LD_1LD1RF_1LG0LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_1RD0LA_0RA1RD_1RD1LF_1RG0RB_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3086_17 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD0RA_0LE1LE_1RF0LD_0RG1LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_1RD0LA_0RE1RE_1LF0RD_0LG1RC_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3086_18 : ~halts (TM_from_str "1RB1LB_1RC0LG_1LD0RD_1LE1RE_0RA1RF_1LB0LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RG_1RD0LD_1RE1LE_0LA1LF_1RB0RF_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3086_19 : ~halts (TM_from_str "1RB1LB_1RC1LE_1LD1RF_0RA0LE_1RB0LB_1RD0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RE_1RD1LF_0LA0RE_1LB0RB_1LD0LG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3086_20 : ~halts (TM_from_str "1RB1LB_1RC1RD_0LA0RA_---0LE_1RF1LE_0LA1LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LD_0RA0LA_---0RE_1LF1RE_0RA1RG_0RF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3086_21 : ~halts (TM_from_str "1RB1LC_0LA0LF_1RD0RB_0RE1RD_1RF1RG_1LB0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RF_1LD0LB_0LE1LD_1LF1LG_1RB0RC_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3086_22 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD1LF_0RE0LD_1LA1RE_1LG0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD1RF_0LE0RD_1RA1LE_1RG0RA_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3086_23 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD1LF_1LA0LD_1LA1RE_0LA0LG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD1RF_1RA0RD_1RA1LE_0RA0RG_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3086_24 : ~halts (TM_from_str "1RB1LC_0LA1LA_0LD0RB_1RE0LE_0RF1LG_1LA0RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RA_0RD0LB_1LE0RE_0LF1RG_1RA0LC_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
