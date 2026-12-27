(* CTL7D_3871.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3871) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3871_00 : ~halts (TM_from_str "1RB0RE_1LC0LD_0RE1LD_1LC1LF_1RG1RA_0LB0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RD_0LE1RD_1RC1RF_1LG1LA_0RB0RC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3871_01 : ~halts (TM_from_str "1RB0RE_1LC0LE_0RD1LB_1RG1RA_1LF0RF_0LA0RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_0LD1RB_1LG1LA_1RF0LF_0RA0LD_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3871_02 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RA1LD_1LC1LF_1RA1RA_1LG0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_1LA1RD_1RC1RF_1LA1LA_1RG0RC_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3871_03 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LD0LB_1LE1RF_1RD0LC_1RD1RG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RD0RB_1RE1LF_1LD0RC_1LD1LG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3871_04 : ~halts (TM_from_str "1RB0RE_1LC0RD_0RA0LD_1LB0LD_1RF0LE_1RG0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_0LA0RD_1RB0RD_1LF0RE_1LG0RD_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3871_05 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LE0LD_1LC1LE_1RF0RG_0RD0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1RE0RD_1RC1RE_1LF0LG_0LD0LA_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3871_06 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RA1LD_1RA0LF_0LC1RF_1RG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1LA1RD_1LA0RF_0RC1LF_1LG0RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3871_07 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RF0RB_1LE0LG_1LB1RA_1RD1RC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1LF0LB_1RE0RG_1RB1LA_1LD1LC_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3871_08 : ~halts (TM_from_str "1RB0RE_1LC0RG_---0RD_0LE1LD_1RF0LF_1RG1LB_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_---0LD_0RE1RD_1LF0RF_1LG1RB_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3871_09 : ~halts (TM_from_str "1RB0RE_1LC1LB_0LD0LC_1LE1RD_1RF1RG_1RC0RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_0RD0RC_1RE1LD_1LF1LG_1LC0LD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3871_10 : ~halts (TM_from_str "1RB0RE_1LC1LB_1LD0LC_0RA1LB_0RF1RE_1RG1LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1RD0RC_0LA1RB_0LF1LE_1LG1RC_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3871_11 : ~halts (TM_from_str "1RB0RE_1LC1LE_1RA1LD_1LC---_1LF1RF_1LG0RA_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RE_1LA1RD_1RC---_1RF1LF_1RG0LA_1RB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3871_12 : ~halts (TM_from_str "1RB0RE_1LC1LF_1RA0LD_0LB0RG_0RA---_0RG1RD_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RF_1LA0RD_0RB0LG_0LA---_0LG1LD_0LC1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3871_13 : ~halts (TM_from_str "1RB0RE_1LC1LF_1RD0LD_1LB1LE_1LD1RA_0LG1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RF_1LD0RD_1RB1RE_1RD1LA_0RG1LA_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3871_14 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LD1LB_0RA0LC_1RF0RE_1LF1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RD1RB_0LA0RC_1LF0LE_1RF1LG_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3871_15 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RA1LD_1LB0LC_0LD1RF_---0LG_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LA1RD_1RB0RC_0RD1LF_---0RG_0LC0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3871_16 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LD_1RA0LC_0LF1RF_0RD0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD0RD_1LA0RC_0RF1LF_0LD0LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3871_17 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1RE1LF_1RA1RC_0LD1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_0RD0RC_1LE1RF_1LA1LC_0RD1LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3871_18 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD1LC_1RA0LF_0RG0RD_1LC0RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD1RC_1LA0RF_0LG0LD_1RC0LF_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3871_19 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LE0LD_1LC0LD_1RA1LE_1LA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RE0RD_1RC0RD_1LA1RE_1RA1LG_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3871_20 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RF0LD_0RE0LC_0LB---_1RG0RC_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1LF0RD_0LE0RC_0RB---_1LG0LC_1RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3871_21 : ~halts (TM_from_str "1RB0RE_1LC1RG_---1LD_1RA0LG_1RA0LF_0LC0RG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_---1RD_1LA0RG_1LA0RF_0RC0LG_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3871_22 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RA1LD_0LB0LF_1RA1RE_0RD1RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LA1RD_0RB0RF_1LA1LE_0LD1LF_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3871_23 : ~halts (TM_from_str "1RB0RE_1RC---_0LD0LC_1RD1LE_1LC1RF_1RG0RE_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_0RD0RC_1LD1RE_1RC1LF_1LG0LE_1LD1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3871_24 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0LF_1LE0RG_0LC1LC_0LA0LC_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1LD0RF_1RE0LG_0RC1RC_0RA0RC_1LA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
