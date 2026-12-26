(* CTL7D_1718.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1718) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1718_00 : ~halts (TM_from_str "1RB1LD_1LC1LE_0RD0LB_1LB1RE_1RF1RG_---0RD_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RE_0LD0RB_1RB1LE_1LF1LG_---0LD_0LA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1718_01 : ~halts (TM_from_str "1RB1LD_1LC1RD_1LA0LC_0RE1LF_1LA1RE_1LG0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LD_1RA0RC_0LE1RF_1RA1LE_1RG0RA_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1718_02 : ~halts (TM_from_str "1RB1LD_1LC1RE_0LA0RA_1LA0LB_1RF0RB_---1RG_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_0RA0LA_1RA0RB_1LF0LB_---1LG_0RE0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1718_03 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LG1RA_---0LE_1RF0LF_0RB1LD_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1RG1LA_---0RE_1LF0RF_0LB1RD_1LF0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1718_04 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RA0RD_0LE1LD_1RF0LF_0RB1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1LA0LD_0RE1RD_1LF0RF_0LB1RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1718_05 : ~halts (TM_from_str "1RB1LD_1LC1RG_0LD0LC_1RD1LE_1LC1RF_1RA0RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_0RD0RC_1LD1RE_1RC1LF_1LA0LE_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1718_06 : ~halts (TM_from_str "1RB1LD_1RC---_1LC0RD_1LE0LD_0RF0LA_0RG1RF_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RC0LD_1RE0RD_0LF0RA_0LG1LF_1LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1718_07 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LA0RC_1LB0LE_1LB0LF_---0LG_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_0RA0LC_1RB0RE_1RB0RF_---0RG_1RD0LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1718_08 : ~halts (TM_from_str "1RB1LD_1RC0LB_0LA0RF_1RE1LA_1RA0RB_0LD1RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RB_0RA0LF_1LE1RA_1LA0LB_0RD1LG_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1718_09 : ~halts (TM_from_str "1RB1LD_1RC0LG_1RD0RB_1RE---_0RF0RA_1LG---_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_1LD0LB_1LE---_0LF0LA_1RG---_1RB0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1718_10 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA0RB_1LG0LE_1LF0LB_0RC---_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA0LB_1RG0RE_1RF0RB_0LC---_0RA1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1718_11 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LD0RD_0RG0LE_1LA1LF_1LE0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_1RD0LD_0LG0RE_1RA1RF_1RE0LE_---1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1718_12 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RC_1LA0LA_1RC1RF_0RG0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA1LC_1RA0RA_1LC1LF_0LG0LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1718_13 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RC_1LE0LA_1LA1LG_---0RG_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1LC_1RE0RA_1RA1RG_---0LG_1RB0LC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1718_14 : ~halts (TM_from_str "1RB1LD_1RC0RF_1RD---_1LA0LE_0LD0LD_1RG1RB_0RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1LD---_1RA0RE_0RD0RD_1LG1LB_0LD1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1718_15 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA0RF_1LA0LE_1LB0LA_1RB---_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_0RA0LF_1RA0RE_1RB0RA_1LB---_1LB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1718_16 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0RF_1RD1LE_1LB0LA_1RB0RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0LF_1LD1RE_1RB0RA_1LB0LE_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1718_17 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1LG_1LC0LE_1RF0RB_0LA---_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1RG_1RC0RE_1LF0LB_0RA---_0RB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1718_18 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD0RF_0LE1LB_1LB1LE_0LA1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1LD0LF_0RE1RB_1RB1RE_0RA1LA_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1718_19 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LF0LE_1LB1RD_---0LG_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RF0RE_1RB1LD_---0RG_1RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1718_20 : ~halts (TM_from_str "1RB1LD_1RC1LD_1LA0RE_0LA0LB_0LA1RF_1RG1RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RD_1RA0LE_0RA0RB_0RA1LF_1LG1LC_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1718_21 : ~halts (TM_from_str "1RB1LD_1RC1LD_1LA0RE_0LA0LB_1LF1RF_1RG1RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RD_1RA0LE_0RA0RB_1RF1LF_1LG1LC_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1718_22 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA1RC_1LA0LA_1RC1RF_0RG0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RE_1RA1LC_1RA0RA_1LC1LF_0LG0LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1718_23 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RF_1LE1LA_0LA0LC_1RG0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LF_1RE1RA_0RA0RC_1LG0LA_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1718_24 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA0LD_1RF1LA_0RC0LC_1RG0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA0RD_1LF1RA_0LC0RC_1LG0LA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
