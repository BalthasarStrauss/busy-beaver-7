(* CTL7D_1160.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1160) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1160_00 : ~halts (TM_from_str "1RB0RE_1LC1LC_1RA0LD_0LB1LB_1RF0LB_1RG---_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RC_1LA0RD_0RB1RB_1LF0RB_1LG---_0LC0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1160_01 : ~halts (TM_from_str "1RB0RE_1LC1LE_1RA0LD_1LB0LG_0RF1LE_1LD1LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RE_1LA0RD_1RB0RG_0LF1RE_1RD1RC_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1160_02 : ~halts (TM_from_str "1RB0RE_1LC1LG_0LD0LC_1RD0RA_1LF1RA_0LE---_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_0RD0RC_1LD0LA_1RF1LA_0RE---_0RB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1160_03 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RF1LD_1RC0LE_0LD1RB_1RG---_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0LF1RD_1LC0RE_0RD1LB_1LG---_0RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1160_04 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_0LE1LE_0RF0LD_1LA1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_0RE1RE_0LF0RD_1RA1LG_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1160_05 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1LA1LF_1RA1RD_0LG0LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_1RA1RF_1LA1LD_0RG0RD_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1160_06 : ~halts (TM_from_str "1RB0RE_1LC1RC_1RF0LD_1RE1RB_1RA1RD_1LG---_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LC_1LF0RD_1LE1LB_1LA1LD_1RG---_1RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1160_07 : ~halts (TM_from_str "1RB0RE_1LC1RE_---0LD_0RA1LF_1RA0LF_1LE0RG_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_---0RD_0LA1RF_1LA0RF_1RE0LG_1LC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1160_08 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LB_1LE1RF_1RF0LE_0RA1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RB_1RE1LF_1LF0RE_0LA1RE_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1160_09 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RA0LD_1LC0LF_1RA0RA_1LD1LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LA0RD_1RC0RF_1LA0LA_1RD1RD_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1160_10 : ~halts (TM_from_str "1RB0RE_1RC---_0LD1LE_0RG1LA_0LF1LE_1RD0LD_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_0RD1RE_0LG1RA_0RF1RE_1LD0RD_1RB0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1160_11 : ~halts (TM_from_str "1RB0RE_1RC---_0LD1RA_0LF1LE_0RC0LE_1RG1LF_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_0RD1LA_0RF1RE_0LC0RE_1LG1RF_0LD1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1160_12 : ~halts (TM_from_str "1RB0RE_1RC0LE_1LD0RC_0LE0LE_1RF0LC_1RA0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RE_1RD0LC_0RE0RE_1LF0RC_1LA0LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1160_13 : ~halts (TM_from_str "1RB0RE_1RC0LE_1RD1RA_1LE1RF_1LG0LD_1LA---_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RE_1LD1LA_1RE1LF_1RG0RD_1RA---_0LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1160_14 : ~halts (TM_from_str "1RB0RE_1RC0LF_1LD0LB_1RC1LE_1RA1RB_---1LG_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RF_1RD0RB_1LC1RE_1LA1LB_---1RG_0RD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1160_15 : ~halts (TM_from_str "1RB0RE_1RC0RA_0LD---_0LE1LD_1LF0RG_1LA0LB_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_0RD---_0RE1RD_1RF0LG_1RA0RB_0RC1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1160_16 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LC0LD_1LE0LB_1LF1LB_0LG0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1RC0RD_1RE0RB_1RF1RB_0RG0LD_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1160_17 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD0LD_1LE0LC_1RA0LD_1RG---_0RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_1RD0RD_1RE0RC_1LA0RD_1LG---_0LD0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1160_18 : ~halts (TM_from_str "1RB0RE_1RC1LC_1RD0RF_1LA0LC_1LF1LD_1RG0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RC_1LD0LF_1RA0RC_1RF1RD_1LG0RE_---0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1160_19 : ~halts (TM_from_str "1RB0RE_1RC1LF_1RD1RG_1LE1RA_0RA0LD_0LB1LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RF_1LD1LG_1RE1LA_0LA0RD_0RB1RB_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1160_20 : ~halts (TM_from_str "1RB0RF_0LC---_0LE1RD_0RC0RG_1LF0LC_1RG1LF_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_0RE1LD_0LC0LG_1RF0RC_1LG1RF_1LA1RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1160_21 : ~halts (TM_from_str "1RB0RF_0LC0LB_0RE1LD_1LB1LG_1LC1RA_---0RA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RB_0LE1RD_1RB1RG_1RC1LA_---0LA_1RG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1160_22 : ~halts (TM_from_str "1RB0RF_0LC0LD_1LF0RD_1LE0RA_0LC---_1LG0LE_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RD_1RF0LD_1RE0LA_0RC---_1RG0RE_1LD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1160_23 : ~halts (TM_from_str "1RB0RF_0LC0LF_---1LD_1RE1LD_1RG1LB_1RE0LE_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RF_---1RD_1LE1RD_1LG1RB_1LE0RE_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1160_24 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LE1RD_1LE---_1RA0LB_0RA0RC_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LG_1RE1LD_1RE---_1LA0RB_0LA0LC_0LE0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
