(* CTL7D_2936.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2936) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2936_00 : ~halts (TM_from_str "1RB0RF_1RC0LG_0RD---_1LE0RB_1RA1LD_1LD1RD_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RG_0LD---_1RE0LB_1LA1RD_1RD1LD_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2936_01 : ~halts (TM_from_str "1RB0RF_1RC0LG_1LD1RF_1LE0LD_1LB0RG_1RA1LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RG_1RD1LF_1RE0RD_1RB0LG_1LA1RF_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2936_02 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LB0RD_1RF0LE_0LB0RG_1RB1RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RD_1RB0LD_1LF0RE_0RB0LG_1LB1LE_1LA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2936_03 : ~halts (TM_from_str "1RB0RF_1RC1RD_1LD0RA_1LE0LC_1RA1LD_---0RG_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LD_1RD0LA_1RE0RC_1LA1RD_---0LG_1RD0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2936_04 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD1LC_1RE0LF_1LF0RA_0LC1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1LD1RC_1LE0RF_1RF0LA_0RC1RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2936_05 : ~halts (TM_from_str "1RB0RG_0LC0LG_1LD1RC_1RE1LB_---0RF_1RE0RA_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RG_1RD1LC_1LE1RB_---0LF_1LE0LA_1RB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2936_06 : ~halts (TM_from_str "1RB0RG_0LC1LB_---1LD_1LE0LD_1LF1RD_1RA0LE_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RB_---1RD_1RE0RD_1RF1LD_1LA0RE_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2936_07 : ~halts (TM_from_str "1RB0RG_0LC1RA_1LG1LD_0RD0LE_1LF1LC_0LC0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LA_1RG1RD_0LD0RE_1RF1RC_0RC0LA_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2936_08 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LD_0RE1LA_1LF0RG_1LG---_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1LD0RD_0LE1RA_1RF0LG_1RG---_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2936_09 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LG_1RE0RC_0RF1RA_1LG1RD_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1LD0RG_1LE0LC_0LF1LA_1RG1LD_0RC1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2936_10 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0RA_1LE1RC_1RF1LD_0LG1RF_0LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1LD0LA_1RE1LC_1LF1RD_0RG1LF_0RG0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2936_11 : ~halts (TM_from_str "1RB0RG_0RC0LD_0LD---_1RE0LG_1RF0RD_1LB0RA_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RD_0RD---_1LE0RG_1LF0LD_1RB0LA_1RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2936_12 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1RA_0LE---_1LB1LF_0LB1RG_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LB_1RD1LA_0RE---_1RB1RF_0RB1LG_1LD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2936_13 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD---_1LE1LC_1LF0LE_0RA0LD_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LE_1RD---_1RE1RC_1RF0RE_0LA0RD_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2936_14 : ~halts (TM_from_str "1RB0RG_0RC1LB_1LD1RF_0LE0LD_1LG1LF_1RC0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RB_1RD1LF_0RE0RD_1RG1RF_1LC0LE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2936_15 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD0RE_0LE0RC_0LF0LD_1RA0RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD0LE_0RE0LC_0RF0RD_1LA0LD_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2936_16 : ~halts (TM_from_str "1RB0RG_1LC---_1RD1RC_1RE1LD_1LF1RG_1LG1LE_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1LD1LC_1LE1RD_1RF1LG_1RG1RE_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2936_17 : ~halts (TM_from_str "1RB0RG_1LC0LC_1LF1RD_0RC1LE_---1LA_0LA---_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RC_1RF1LD_0LC1RE_---1RA_0RA---_0RD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2936_18 : ~halts (TM_from_str "1RB0RG_1LC0LC_1RD1RC_1LE0RA_1RF0LF_1LC0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RC_1LD1LC_1RE0LA_1LF0RF_1RC0RE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2936_19 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RE0RD_1LB1LD_0LA1RF_---1RA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_1LE0LD_1RB1RD_0RA1LF_---1LA_1RG0LC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2936_20 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RF0LD_1LE---_1RF0LG_0RA0RC_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_1LF0RD_1RE---_1LF0RG_0LA0LC_0RF1RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2936_21 : ~halts (TM_from_str "1RB0RG_1LC0RA_---0LD_0LE0LF_1RE1LD_1RB1LG_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_---0RD_0RE0RF_1LE1RD_1LB1RG_0LC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2936_22 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LE1LD_1LC---_0RF1LG_1RE0LG_0LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RE1RD_1RC---_0LF1RG_1LE0RG_0RF1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2936_23 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RF1LD_0LE1RB_0LC1LE_1LD---_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1LF1RD_0RE1LB_0RC1RE_1RD---_1LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2936_24 : ~halts (TM_from_str "1RB0RG_1LC0RB_1RA0LD_1LE0LE_1LF0LC_1RG---_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LB_1LA0RD_1RE0RE_1RF0RC_1LG---_0LD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
