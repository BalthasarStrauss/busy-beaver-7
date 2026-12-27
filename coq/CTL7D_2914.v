(* CTL7D_2914.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2914) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2914_00 : ~halts (TM_from_str "1RB1RE_0LC1RE_0LD1LC_0RA0LG_1RF0RG_1LB---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LE_0RD1RC_0LA0RG_1LF0LG_1RB---_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2914_01 : ~halts (TM_from_str "1RB1RE_0RC---_1LD0LF_0RA0LF_1RC0RE_0LB1LG_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1RD0RF_0LA0RF_1LC0LE_0RB1RG_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2914_02 : ~halts (TM_from_str "1RB1RE_0RC---_1LD0LG_1RA0LC_1RF0RA_1RC0RC_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1RD0RG_1LA0RC_1LF0LA_1LC0LC_0RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2914_03 : ~halts (TM_from_str "1RB1RE_0RC1LD_0LD1RG_0LE0RC_0LF1LD_1RG1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RD_0RD1LG_0RE0LC_0RF1RD_1LG1RC_0LA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2914_04 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD1RC_1RA0LA_1LB0LE_1LG0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RF_1RD1LC_1LA0RA_1RB0RE_1RG0RD_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2914_05 : ~halts (TM_from_str "1RB1RE_0RC1RA_0RD1RB_0LE0RD_1LF1RG_0LA0LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LA_0LD1LB_0RE0LD_1RF1LG_0RA0RF_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2914_06 : ~halts (TM_from_str "1RB1RE_0RC1RC_1LD0RD_0LA0LF_0LB1LG_1RA1LE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LC_1RD0LD_0RA0RF_0RB1RG_1LA1RE_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2914_07 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LD0LG_0RE0LF_0RA1LC_0LD1LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LD_1RD0RG_0LE0RF_0LA1RC_0RD1RC_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2914_08 : ~halts (TM_from_str "1RB1RE_0RC1RF_1RD0RD_1LE0RG_0LF0LE_0RA0LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LF_1LD0LD_1RE0LG_0RF0RE_0LA0RD_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2914_09 : ~halts (TM_from_str "1RB1RE_0RC1RG_1RD1RB_1LA---_1LA1LF_0LE1LE_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LG_1LD1LB_1RA---_1RA1RF_0RE1RE_1LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2914_10 : ~halts (TM_from_str "1RB1RE_1LB1RC_---1RD_1RE0LG_1LF0RF_1RA1LD_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1LC_---1LD_1LE0RG_1RF0LF_1LA1RD_0RA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2914_11 : ~halts (TM_from_str "1RB1RE_1LC---_0RD1LD_1RA0LG_1LE0RF_1LG0LC_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_0LD1RD_1LA0RG_1RE0LF_1RG0RC_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2914_12 : ~halts (TM_from_str "1RB1RE_1LC---_1RE0LD_0RC0LC_0LF1RF_1RA0LG_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1LE0RD_0LC0RC_0RF1LF_1LA0RG_1LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2914_13 : ~halts (TM_from_str "1RB1RE_1LC---_1RE1LD_0LC0LG_0RA0RF_0LG0LC_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1LE1RD_0RC0RG_0LA0LF_0RG0RC_1LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2914_14 : ~halts (TM_from_str "1RB1RE_1LC0LA_0LD0LC_1RD1LB_0RF1RG_1RA1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0RD0RC_1LD1RB_0LF1LG_1LA1LA_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2914_15 : ~halts (TM_from_str "1RB1RE_1LC0LA_0RA0LD_1LB0LD_0LF1RF_0RC0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0LA0RD_1RB0RD_0RF1LF_0LC0LG_1LC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2914_16 : ~halts (TM_from_str "1RB1RE_1LC0RC_0RA0LD_1LB0LD_1LG0RF_1LA0RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LC_0LA0RD_1RB0RD_1RG0LF_1RA0LG_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2914_17 : ~halts (TM_from_str "1RB1RE_1LC0RC_0RA0LD_1LB1LF_0RG1RF_0RC---_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LC_0LA0RD_1RB1RF_0LG1LF_0LC---_0LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2914_18 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0LD_0RG1RF_0RC---_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0RD_0LG1LF_0LC---_0RG0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2914_19 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB1LF_0RG1RF_0RC---_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1RF_0LG1LF_0LC---_0RB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2914_20 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB1LF_1LG1RF_0RC---_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1RF_1RG1LF_0LC---_1RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2914_21 : ~halts (TM_from_str "1RB1RE_1LC0RD_1RB1LD_1RC0LE_1RF0LD_1RG---_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_1LB1RD_1LC0RE_1LF0RD_1LG---_1LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2914_22 : ~halts (TM_from_str "1RB1RE_1LC1LD_0RA1LD_0LB1LF_0RA1RA_1LG0RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RD_0LA1RD_0RB1RF_0LA1LA_1RG0LC_---0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2914_23 : ~halts (TM_from_str "1RB1RE_1LC1LD_0RG0LD_1RA0LB_0RF---_0RG1RA_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RD_0LG0RD_1LA0RB_0LF---_0LG1LA_1RC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2914_24 : ~halts (TM_from_str "1RB1RE_1LC1RA_1LD0LC_1LA1LG_0RF0LD_1RA1LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1RD0RC_1RA1RG_0LF0RD_1LA1RA_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
