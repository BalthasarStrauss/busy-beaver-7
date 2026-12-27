(* CTL7D_4222.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4222) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4222_00 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0LE_1RF0RA_0LC0LG_0RC0RD_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1RD0RE_1LF0LA_0RC0RG_0LC0LD_1RE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4222_01 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RE_1RF0LA_0LB0LD_1RG0RC_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1RD0LE_1LF0RA_0RB0RD_1LG0LC_1RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4222_02 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1RD_1LF0RA_0RC1LD_---1LG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD1LD_1RF0LA_0LC1RD_---1RG_1LB0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4222_03 : ~halts (TM_from_str "1RB1LE_1RC0RB_0LD1RA_---1LC_1LG0LF_1RA0LA_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_0RD1LA_---1RC_1RG0RF_1LA0RA_0LF1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4222_04 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD1RF_1LE0LE_1RB0LD_1RG---_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD1LF_1RE0RE_1LB0RD_1LG---_0LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4222_05 : ~halts (TM_from_str "1RB1LE_1RC0RE_1RD0LD_1LE0RG_1RF0LE_0RC1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LE_1LD0RD_1RE0LG_1LF0RE_0LC1RB_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4222_06 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD0LE_1RF1RA_0LC0LC_0RC0RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD0RE_1LF1LA_0RC0RC_0LC0LD_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4222_07 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD0RG_1RE---_1LB0LA_1LA1RF_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RF_1LD0LG_1LE---_1RB0RA_1RA1LF_1RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4222_08 : ~halts (TM_from_str "1RB1LE_1RC1RE_1LD0LE_1RG1RA_1RF0LC_0LE---_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_1RD0RE_1LG1LA_1LF0RC_0RE---_0LC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4222_09 : ~halts (TM_from_str "1RB1LE_1RC1RE_1RD1LF_1LA0RA_1RG0LC_1LC1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_1LD1RF_1RA0LA_1LG0RC_1RC1RE_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4222_10 : ~halts (TM_from_str "1RB1LE_1RC1RG_0RD0LB_1LE0LA_0LF0LA_1LA0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_0LD0RB_1RE0RA_0RF0RA_1RA0RF_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4222_11 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0LE_1RF1RA_0LC0LC_0RC0RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0RE_1LF1LA_0RC0RC_0LC0LD_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4222_12 : ~halts (TM_from_str "1RB1LF_0LB0RC_1LD0LA_1RE1LD_1LA0RD_1LG0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB0LC_1RD0RA_1LE1RD_1RA0LD_1RG0RC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4222_13 : ~halts (TM_from_str "1RB1LF_0LB1LC_0LD1LC_1RE0LE_1RA0LF_---0RG_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB1RC_0RD1RC_1LE0RE_1LA0RF_---0LG_1RC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4222_14 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LA0LB_1RE0LE_1RC1LG_0LD0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LD_1RA0RB_1LE0RE_1LC1RG_0RD0LD_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4222_15 : ~halts (TM_from_str "1RB1LF_0LC0RG_---1LD_1LE0LA_0RA0LD_1RG---_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LG_---1RD_1RE0RA_0LA0RD_1LG---_1LE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4222_16 : ~halts (TM_from_str "1RB1LF_0LC1LE_1RD1LB_0LB0RE_0RA0RD_0LG---_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RE_1LD1RB_0RB0LE_0LA0LD_0RG---_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4222_17 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LD1LC_1LA0RA_1RG1RD_1RB0LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LE_1RD1RC_1RA0LA_1LG1LD_1LB0RA_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4222_18 : ~halts (TM_from_str "1RB1LF_0RC0LE_1LD0RA_1RE1LF_---1RF_1RC0LG_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_1RD0LA_1LE1RF_---1LF_1LC0RG_0RB0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4222_19 : ~halts (TM_from_str "1RB1LF_0RC0RA_1LD1RG_1LE0LE_1RB0LD_1LB---_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LA_1RD1LG_1RE0RE_1LB0RD_1RB---_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4222_20 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LA0LB_1LE0RE_0LA1LG_0LE0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LD_1RA0RB_1RE0LE_0RA1RG_0RE0RC_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4222_21 : ~halts (TM_from_str "1RB1LF_0RC1LA_1RD0RF_1RE0LG_1LB1RD_0LA1RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RA_1LD0LF_1LE0RG_1RB1LD_0RA1LG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4222_22 : ~halts (TM_from_str "1RB1LF_1LC---_0RD0LC_1LB1RE_0LF0LE_1RF0RG_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_0LD0RC_1RB1LE_0RF0RE_1LF0LG_0LA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4222_23 : ~halts (TM_from_str "1RB1LF_1LC0LA_0RB1LD_1RE1LD_1LA0RD_1LG0LB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_0LB1RD_1LE1RD_1RA0LD_1RG0RB_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4222_24 : ~halts (TM_from_str "1RB1LF_1LC0LD_1LD1LC_1LE1RF_1RA0LA_0LG0LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RD_1RD1RC_1RE1LF_1LA0RA_0RG0RE_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
