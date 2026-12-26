(* CTL7D_1222.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1222) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1222_00 : ~halts (TM_from_str "1RB1LA_1RC0RA_0LD1RA_1LA0LE_1LG0LF_1RE1LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_0RD1LA_1RA0RE_1RG0RF_1LE1RD_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1222_01 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1RF_1LA0LE_1LD0LE_0RA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1LF_1RA0RE_1RD0RE_0LA1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1222_02 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1RF_1RA0LE_1LD0LE_0RA1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1LF_1LA0RE_1RD0RE_0LA1LG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1222_03 : ~halts (TM_from_str "1RB1LA_1RC0RA_1RD1RG_1LE1RC_1LF0LE_1LA0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1LD1LG_1RE1LC_1RF0RE_1RA0RF_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1222_04 : ~halts (TM_from_str "1RB1LA_1RC0RC_1RD1RA_0LE0LG_1RA0LF_1RA1LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LC_1LD1LA_0RE0RG_1LA0RF_1LA1RE_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1222_05 : ~halts (TM_from_str "1RB1LA_1RC0RF_1LD0RA_1LB1LE_1RD0LD_0RG0LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LF_1RD0LA_1RB1RE_1LD0RD_0LG0RA_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1222_06 : ~halts (TM_from_str "1RB1LB_0LC0LA_1LF1LD_1RE1LA_---1RF_1RG0RC_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_1RF1RD_1LE1RA_---1LF_1LG0LC_1LA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1222_07 : ~halts (TM_from_str "1RB1LB_0LC0LE_0RA1LD_1LA---_1RG1RF_0RE0LB_1LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RE_0LA1RD_1RA---_1LG1LF_0LE0RB_1RF0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1222_08 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LA0LD_0RE1LG_1LC1RD_1RD0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LF_1RA0RD_0LE1RG_1RC1LD_1LD0RD_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1222_09 : ~halts (TM_from_str "1RB1LB_0LC1RE_1RA1LD_1LC0LF_1LC0RB_1LG0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LE_1LA1RD_1RC0RF_1RC0LB_1RG0RA_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1222_10 : ~halts (TM_from_str "1RB1LB_0RC0LD_0RD1LC_1LE0LA_1LF1LF_1LB1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_0LD1RC_1RE0RA_1RF1RF_1RB1RG_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1222_11 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD1RE_0LA0LF_1LD0RB_1LC0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD1LE_0RA0RF_1RD0LB_1RC0RG_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1222_12 : ~halts (TM_from_str "1RB1LB_0RC0LF_0LD1RD_1RE0RF_1LA1RG_1LB0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RF_0RD1LD_1LE0LF_1RA1LG_1RB0RA_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1222_13 : ~halts (TM_from_str "1RB1LB_0RC0LF_1LD1RE_0LA0RD_1RD---_0LG1LD_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RF_1RD1LE_0RA0LD_1LD---_0RG1RD_1LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1222_14 : ~halts (TM_from_str "1RB1LB_0RC1RD_1RD1RG_1LE0RA_---0LF_0LG1LD_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LD_1LD1LG_1RE0LA_---0RF_0RG1RD_1LA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1222_15 : ~halts (TM_from_str "1RB1LB_1LC0RE_0RG1LD_0LE0LA_1LA0LF_1RC---_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_0LG1RD_0RE0RA_1RA0RF_1LC---_0RA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1222_16 : ~halts (TM_from_str "1RB1LB_1LC1LA_1LF0LD_1LE---_1RB0LG_1RG1RE_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RA_1RF0RD_1RE---_1LB0RG_1LG1LE_1RC0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1222_17 : ~halts (TM_from_str "1RB1LB_1LC1RD_1RF1RA_0RB1LE_---0RF_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LD_1LF1LA_0LB1RE_---0LF_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1222_18 : ~halts (TM_from_str "1RB1LB_1LC1RE_1LD0LD_1RA0LC_0RF0RD_1RD0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_1RD0RD_1LA0RC_0LF0LD_1LD0LG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1222_19 : ~halts (TM_from_str "1RB1LB_1LC1RE_1LD0RC_1RA1LD_0RB1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_1RD0LC_1LA1RD_0LB1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1222_20 : ~halts (TM_from_str "1RB1LB_1RC0LA_1LD0RF_0RB0LE_---1LC_1LG1RG_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1RD0LF_0LB0RE_---1RC_1RG1LG_1RB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1222_21 : ~halts (TM_from_str "1RB1LB_1RC0LB_1RD0RA_1RE0RG_0LF1RA_1LB1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RB_1LD0LA_1LE0LG_0RF1LA_1RB1RF_---0LF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1222_22 : ~halts (TM_from_str "1RB1LB_1RC0LB_1RD0RF_1LE1LB_0LG0LD_0RA0RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RB_1LD0LF_1RE1RB_0RG0RD_0LA0LC_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1222_23 : ~halts (TM_from_str "1RB1LB_1RC0LF_1LD0RA_1LB1LE_---1LD_1RB0LG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RF_1RD0LA_1RB1RE_---1RD_1LB0RG_1RB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1222_24 : ~halts (TM_from_str "1RB1LB_1RC0RG_1LD0RF_1RE0LD_0LA0RD_1RA---_0LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LG_1RD0LF_1LE0RD_0RA0LD_1LA---_0RG0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
