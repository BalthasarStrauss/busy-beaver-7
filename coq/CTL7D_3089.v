(* CTL7D_3089.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3089) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3089_00 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LD0RF_1LE0LG_0LA0LD_0RB0RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1RD0LF_1RE0RG_0RA0RD_0LB0LE_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3089_01 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD0LE_1RA0LA_1LE1LF_0LG---_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LB_1RD0RE_1LA0RA_1RE1RF_0RG---_0LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3089_02 : ~halts (TM_from_str "1RB1LD_0RC0RB_1RD0LE_0LA1LD_1LE1LF_0LG---_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LB_1LD0RE_0RA1RD_1RE1RF_0RG---_0LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3089_03 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LC1RA_0RD0LA_1LA0RF_0LG1RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1RC1LA_0LD0RA_1RA0LF_0RG1LF_---1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3089_04 : ~halts (TM_from_str "1RB1LD_0RC1RG_0LD0LA_1RE1LF_1LC1RB_0LD1LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LG_0RD0RA_1LE1RF_1RC1LB_0RD1RA_---0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3089_05 : ~halts (TM_from_str "1RB1LD_1LC0RA_1RE1LD_0LE1LG_0LB0RF_1RE1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_1LE1RD_0RE1RG_0RB0LF_1LE1RG_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3089_06 : ~halts (TM_from_str "1RB1LD_1LC0RB_1RE0LD_1RC0LA_1RB1RF_1RE0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LB_1LE0RD_1LC0RA_1LB1LF_1LE0LG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3089_07 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LG1RD_1LG1RE_1RF1LA_1RC---_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1RG1LD_1RG1LE_1LF1RA_1LC---_1RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3089_08 : ~halts (TM_from_str "1RB1LD_1LC0RG_0RE0RA_0LC---_1LF1LG_1LA0LB_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_0LE0LA_0RC---_1RF1RG_1RA0RB_1RE1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3089_09 : ~halts (TM_from_str "1RB1LD_1LC1LB_---1RA_0RD0LE_0LF1LE_1RG0RD_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RB_---1LA_0LD0RE_0RF1RE_1LG0LD_1LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3089_10 : ~halts (TM_from_str "1RB1LD_1LC1RC_1LF0RA_0LE0LG_1LA1LB_---1RC_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LC_1RF0LA_0RE0RG_1RA1RB_---1LC_1RD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3089_11 : ~halts (TM_from_str "1RB1LD_1LC1RD_1LF0RB_1LE1RG_---1LC_0LA0LC_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LD_1RF0LB_1RE1LG_---1RC_0RA0RC_1RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3089_12 : ~halts (TM_from_str "1RB1LD_1LC1RG_0LD0LC_1RD1LE_1LC1RF_1RA0RE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_0RD0RC_1LD1RE_1RC1LF_1LA0LE_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3089_13 : ~halts (TM_from_str "1RB1LD_1LC1RG_0LE0RA_0LC0LF_1RF---_1LB1LA_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_0RE0LA_0RC0RF_1LF---_1RB1RA_1RF1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3089_14 : ~halts (TM_from_str "1RB1LD_1RC---_0LD0RE_1RD0RE_1LF1RA_1LG0LG_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0RD0LE_1LD0LE_1RF1LA_1RG0RG_0RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3089_15 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RF_0LE1LC_0LF0RA_0LA1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LF_0RE1RC_0RF0LA_0RA1RG_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3089_16 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD0RG_1LE---_0LD1LF_1LA1LG_0LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1LD0LG_1RE---_0RD1RF_1RA1RG_0RF1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3089_17 : ~halts (TM_from_str "1RB1LD_1RC0RC_0LA1RB_1LF1LE_1LD0LG_1LA---_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_0RA1LB_1RF1RE_1RD0RG_1RA---_1RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3089_18 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LD0LF_1LA1LE_0LC1LC_0RA0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1RD0RF_1RA1RE_0RC1RC_0LA0RG_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3089_19 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA0RF_0RF0LE_1LA1LG_---1RA_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA0LF_0LF0RE_1RA1RG_---1LA_1RC1RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3089_20 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LC_0LE0LE_1RF0LC_0RG---_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RC_0RE0RE_1LF0RC_0LG---_0LB0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3089_21 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LA_1LG0LE_1LC1RE_1RG1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RA_1RG0RE_1RC1LE_1LG1RF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3089_22 : ~halts (TM_from_str "1RB1LD_1RC0RG_0RD0LC_1LE1RG_1LF1RF_1LC0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_0LD0RC_1RE1LG_1RF1LF_1RC0RE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3089_23 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD0RE_0LA1LD_1RB0RF_1RE0LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RD0LE_0RA1RD_1LB0LF_1LE0RE_---1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3089_24 : ~halts (TM_from_str "1RB1LD_1RC1LD_1LA0RF_0RE0LB_---1LF_0LA1RG_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RD_1RA0LF_0LE0RB_---1RF_0RA1LG_1LE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
