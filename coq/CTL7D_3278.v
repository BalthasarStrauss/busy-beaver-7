(* CTL7D_3278.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3278) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3278_00 : ~halts (TM_from_str "1RB1LE_1LC0RD_0RD0LC_1LA1RD_1LF1LG_1LC0LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0LD0RC_1RA1LD_1RF1RG_1RC0RA_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3278_01 : ~halts (TM_from_str "1RB1LE_1LC1LG_---1RD_0RE1RE_1LF1RD_0LA1LB_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RG_---1LD_0LE1LE_1RF1LD_0RA1RB_0LA0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3278_02 : ~halts (TM_from_str "1RB1LE_1LC1RA_1RG1LD_0RB1LF_1RB0LF_1LA1LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LA_1LG1RD_0LB1RF_1LB0RF_1RA1RC_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3278_03 : ~halts (TM_from_str "1RB1LE_1LC1RE_1RA1LD_0LC1LF_1RG0RA_1RA0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LE_1LA1RD_0RC1RF_1LG0LA_1LA0RB_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3278_04 : ~halts (TM_from_str "1RB1LE_1LC1RF_1RD0LB_0RE0RC_1LF0LC_1LG1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LF_1LD0RB_0LE0LC_1RF0RC_1RG1LA_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3278_05 : ~halts (TM_from_str "1RB1LE_1LC1RF_1RD0LC_1LA---_0LD1LA_1RA0RG_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LF_1LD0RC_1RA---_0RD1RA_1LA0LG_0RA1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3278_06 : ~halts (TM_from_str "1RB1LE_1LC1RG_1LE0LD_0RE---_0LF0LC_1LA0LB_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LG_1RE0RD_0LE---_0RF0RC_1RA0RB_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3278_07 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LB1RE_0LA1LD_0RF1RG_---1RA_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RD_1RB1LE_0RA1RD_0LF1LG_---1LA_0LA1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3278_08 : ~halts (TM_from_str "1RB1LE_1RC0LE_1RD0RA_1LB1RF_0LB0LA_0RG---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RE_1LD0LA_1RB1LF_0RB0RA_0LG---_0RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3278_09 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1RA_1LE0LD_1LF1LC_1RG---_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD1LA_1RE0RD_1RF1RC_1LG---_0LB1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3278_10 : ~halts (TM_from_str "1RB1LE_1RC0LG_0LD1LA_---1RE_1RF1LC_1LA0RB_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_0RD1RA_---1LE_1LF1RC_1RA0LB_0RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3278_11 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LD0LE_1RB1RA_---1LF_0LG1LB_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_1RD0RE_1LB1LA_---1RF_0RG1RB_1RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3278_12 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LD0RG_1LF0LA_0LD0RA_1RF0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_1RD0LG_1RF0RA_0RD0LA_1LF0RE_1LB---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3278_13 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LD1RF_1LB1LE_0LD1LA_1RG0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_1RD1LF_1RB1RE_0RD1RA_1LG0RG_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3278_14 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RA_---0LA_1LA0LG_1LG1RB_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD0LA_---0RA_1RA0RG_1RG1LB_0RD1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3278_15 : ~halts (TM_from_str "1RB1LE_1RC0RG_0RD1RE_1LB---_1LF0LA_1RG1LA_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_0LD1LE_1RB---_1RF0RA_1LG1RA_1RF1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3278_16 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD1RF_1RE1RF_1LA0LA_0RA0RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1LD1LF_1LE1LF_1RA0RA_0LA0LE_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3278_17 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RD_1RG1LE_0LA1LF_0RC1LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0LD_1LG1RE_0RA1RF_0LC1RA_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3278_18 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD1RB_---1RA_1LF0LA_1RG1RC_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD1LB_---1LA_1RF0RA_1LG1LC_1RA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3278_19 : ~halts (TM_from_str "1RB1LF_0LC---_1RF0LD_1LE1LD_1LC1RE_1RA0RG_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC---_1LF0RD_1RE1RD_1RC1LE_1LA0LG_0LC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3278_20 : ~halts (TM_from_str "1RB1LF_0LC0RC_1RE0LD_1LC0LD_1LA0RE_0LA0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LC_1LE0RD_1RC0RD_1RA0LE_0RA0RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3278_21 : ~halts (TM_from_str "1RB1LF_0LC1LA_1RD1LC_1LE0RC_---1LA_1LD0LG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RA_1LD1RC_1RE0LC_---1RA_1RD0RG_1RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3278_22 : ~halts (TM_from_str "1RB1LF_0RC0LF_1RD1LC_1LE0RC_1LB0RA_1LE0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RF_1LD1RC_1RE0LC_1RB0LA_1RE0RG_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3278_23 : ~halts (TM_from_str "1RB1LF_0RC0RD_1RD1LE_1LE1RB_1LA0LC_0LG1RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LD_1LD1RE_1RE1LB_1RA0RC_0RG1LC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3278_24 : ~halts (TM_from_str "1RB1LF_0RC0RF_1LD1RD_0LE0RC_0RA0LC_1LG---_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LF_1RD1LD_0RE0LC_0LA0RC_1RG---_1LG0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
