(* CTL7D_134.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 134) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_134_00 : ~halts (TM_from_str "1RB1LD_1LC1LG_0LD0LC_0RE0LB_1RF1RA_0RA0RD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RG_0RD0RC_0LE0RB_1LF1LA_0LA0LD_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_134_01 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_1RF0LC_1LD0LG_1LG1RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1RE1RA_1LF0RC_1RD0RG_1RG1LF_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_134_02 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_1RF0LC_1RC0LG_1LG1RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1RE1RA_1LF0RC_1LC0RG_1RG1LF_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_134_03 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_1RG0LC_0LF0LE_1RD---_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1RE1RA_1LG0RC_0RF0RE_1LD---_0LE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_134_04 : ~halts (TM_from_str "1RB1LD_1LC1RC_0RA0RD_1RG1LE_0LF1LF_1LA0RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LC_0LA0LD_1LG1RE_0RF1RF_1RA0LE_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_134_05 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LE0RA_1RE1LG_1LF0RC_0LA0LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1RE0LA_1LE1RG_1RF0LC_0RA0RE_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_134_06 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RC0LD_0LE1LA_1LB---_0RG1RB_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1LC0RD_0RE1RA_1RB---_0LG1LB_0LD0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_134_07 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RE0LD_0LE0LF_1LA0RA_0LG1RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1LE0RD_0RE0RF_1RA0LA_0RG1LB_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_134_08 : ~halts (TM_from_str "1RB1LD_1LC1RG_---1RA_0LE1LE_1RF0LG_0RC0LA_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_---1LA_0RE1RE_1LF0RG_0LC0RA_1LB0LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_134_09 : ~halts (TM_from_str "1RB1LD_1LC1RG_---1RA_0LE1LE_1RF0LG_0RC0LA_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_---1LA_0RE1RE_1LF0RG_0LC0RA_1LB1LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_134_10 : ~halts (TM_from_str "1RB1LD_1RC---_0RD1RD_0RE0LF_1LE0LA_1LG1LA_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0LD1LD_0LE0RF_1RE0RA_1RG1RA_0LA0RD") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_134_11 : ~halts (TM_from_str "1RB1LD_1RC---_0RD1RD_0RE0LF_1LE0LA_1LG1LA_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0LD1LD_0LE0RF_1RE0RA_1RG1RA_0LE0RD") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_134_12 : ~halts (TM_from_str "1RB1LD_1RC---_0RD1RG_1LE0LF_1RA0RF_1LG0LD_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0LD1LG_1RE0RF_1LA0LF_1RG0RD_0LC1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_134_13 : ~halts (TM_from_str "1RB1LD_1RC---_1LD1RE_1LE0LA_1RF0LA_1RD1RG_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RD1LE_1RE0RA_1LF0RA_1LD1LG_1LC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_134_14 : ~halts (TM_from_str "1RB1LD_1RC---_1RD0LE_1LE0RC_1RB1LF_0LA0LG_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1LD0RE_1RE0LC_1LB1RF_0RA0RG_0LC1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_134_15 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LA0RE_0LA1LD_1LB0RF_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_1RA0LE_0RA1RD_1RB0LF_1LG1RF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_134_16 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LB0LE_0RC1LG_1RE0RF_0LB1RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_1RB0RE_0LC1RG_1LE0LF_0RB1LF_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_134_17 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LD0RE_0LA1LD_1LB0RF_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_1RD0LE_0RA1RD_1RB0LF_1LG1RF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_134_18 : ~halts (TM_from_str "1RB1LD_1RC0LA_1RD0RE_0LA1LD_1LB0RF_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_1LD0LE_0RA1RD_1RB0LF_1LG1RF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_134_19 : ~halts (TM_from_str "1RB1LD_1RC0LC_0RD1RF_1LE1RB_1RC0LG_1LA0RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RC_0LD1LF_1RE1LB_1LC0RG_1RA0LB_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_134_20 : ~halts (TM_from_str "1RB1LD_1RC0LD_1LA0RE_0LA1LD_1LB0RF_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RD_1RA0LE_0RA1RD_1RB0LF_1LG1RF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_134_21 : ~halts (TM_from_str "1RB1LD_1RC0LD_1RD0RE_0LA1LD_1LB0RF_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RD_1LD0LE_0RA1RD_1RB0LF_1LG1RF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_134_22 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA0RE_0LA0LA_1RB1RA_---1LG_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1RA0LE_0RA0RA_1LB1LA_---1RG_0RB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_134_23 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA0RE_0LA0RA_1RB1RA_---1LG_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1RA0LE_0RA0LA_1LB1LA_---1RG_0RB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_134_24 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA0RE_0LA0RA_1RB1RA_---1LG_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1RA0LE_0RA0LA_1LB1LA_---1RG_0RB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
