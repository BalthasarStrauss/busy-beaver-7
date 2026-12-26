(* CTL7D_1657.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1657) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1657_00 : ~halts (TM_from_str "1RB1LC_1LC1RB_1LF1LD_1LA0RE_1LE1RD_---1LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LB_1RF1RD_1RA0LE_1RE1LD_---1RG_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1657_01 : ~halts (TM_from_str "1RB1LC_1LC1RE_1LF0LD_1RE0LE_0RB1LG_1RE0RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LE_1RF0RD_1LE0RE_0LB1RG_1LE0LA_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1657_02 : ~halts (TM_from_str "1RB1LC_1LC1RF_1LA0LD_0RE1LA_0LC---_0RG0RD_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LF_1RA0RD_0LE1RA_0RC---_0LG0LD_1LD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1657_03 : ~halts (TM_from_str "1RB1LC_1RC---_1RD1LE_1LA1RE_0RF0LA_0RC1RG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1LD1RE_1RA1LE_0LF0RA_0LC1LG_0LA0RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1657_04 : ~halts (TM_from_str "1RB1LC_1RC0LF_1RD1RE_1LE0RA_1RG1LB_1LE0LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RF_1LD1LE_1RE0LA_1LG1RB_1RE0RB_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1657_05 : ~halts (TM_from_str "1RB1LC_1RC0LG_1RD1RE_0LA---_1LE0RF_1LG1RC_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RG_1LD1LE_0RA---_1RE0LF_1RG1LC_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1657_06 : ~halts (TM_from_str "1RB1LC_1RC0RA_1LD1RE_1LA1RD_0RG1LF_0LB0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LA_1RD1LE_1RA1LD_0LG1RF_0RB0RA_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1657_07 : ~halts (TM_from_str "1RB1LC_1RC0RF_0LD0LB_---1LE_1RF0LA_1RG0RE_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_0RD0RB_---1RE_1LF0RA_1LG0LE_1RA1LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1657_08 : ~halts (TM_from_str "1RB1LC_1RC1RC_1LD0LG_1LE0RA_1RF0LC_0LD1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LC_1RD0RG_1RE0LA_1LF0RC_0RD1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1657_09 : ~halts (TM_from_str "1RB1LC_1RC1RE_0LD1LA_0RA0LC_1RF0RG_1RB---_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_0RD1RA_0LA0RC_1LF0LG_1LB---_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1657_10 : ~halts (TM_from_str "1RB1LD_0LC0LF_1LG1RD_1LE0LG_---1LF_1LC0RG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0RF_1RG1LD_1RE0RG_---1RF_1RC0LG_1LA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1657_11 : ~halts (TM_from_str "1RB1LD_0LC0RC_1LA1RC_0LE1LF_0LB0LE_0LA0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LC_1RA1LC_0RE1RF_0RB0RE_0RA0RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1657_12 : ~halts (TM_from_str "1RB1LD_0RC0LG_1RD0RE_0LE0LD_1RA1RF_1RG---_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RG_1LD0LE_0RE0RD_1LA1LF_1LG---_1RD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1657_13 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RB_0LE0LC_1LA0LF_0LG---_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LB_1RD1LB_0RE0RC_1RA0RF_0RG---_0LD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1657_14 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LD---_0LE0LC_1LA0RC_1RG0LC_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LF_1RD---_0RE0RC_1RA0LC_1LG0RC_0LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1657_15 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD0RG_0RE---_0LA1LF_1LE0LE_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD0LG_0LE---_0RA1RF_1RE0RE_1RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1657_16 : ~halts (TM_from_str "1RB1LD_0RC1RG_1LD1RA_0LE0LA_1RC0RF_0LD---_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LG_1RD1LA_0RE0RA_1LC0LF_0RD---_0LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1657_17 : ~halts (TM_from_str "1RB1LD_1LB0RC_1RD1LC_0RF1LE_1LB0LC_---1RG_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB0LC_1LD1RC_0LF1RE_1RB0RC_---1LG_0LE1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1657_18 : ~halts (TM_from_str "1RB1LD_1LC0LE_0LD0LC_1RD1LB_1RB1RF_0RG---_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RE_0RD0RC_1LD1RB_1LB1LF_0LG---_1LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1657_19 : ~halts (TM_from_str "1RB1LD_1LC0RC_1RB1RA_0LE1LA_1RC0LF_1RB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LC_1LB1LA_0RE1RA_1LC0RF_1LB1RG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1657_20 : ~halts (TM_from_str "1RB1LD_1LC1LA_1LA0RD_0LE1LD_1RF0LF_0RC1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RA_1RA0LD_0RE1RD_1LF0RF_0LC1RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1657_21 : ~halts (TM_from_str "1RB1LD_1LC1LB_---1LD_1RE1LG_1RA1RF_0RB0RD_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RB_---1RD_1LE1RG_1LA1LF_0LB0LD_1LE0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1657_22 : ~halts (TM_from_str "1RB1LD_1LC1LE_---1RA_1LA0RE_0LF1LE_1RG0LG_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RE_---1LA_1RA0LE_0RF1RE_1LG0RG_0LD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1657_23 : ~halts (TM_from_str "1RB1LD_1LC1LG_1RE1LD_1RE0LF_1LF0RC_1LB0LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RG_1LE1RD_1LE0RF_1RF0LC_1RB0RA_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1657_24 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LA1RD_0LG0RE_1LB1RF_0RB0LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1RA1LD_0RG0LE_1RB1LF_0LB0RD_---0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
