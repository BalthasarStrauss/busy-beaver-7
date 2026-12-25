(* CTL7D_471.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 471) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_471_00 : ~halts (TM_from_str "1RB0LG_0LC1LF_1LA1RD_0LE---_1RC0RF_1RE0LF_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RF_1RA1LD_0RE---_1LC0LF_1LE0RF_1LA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_471_01 : ~halts (TM_from_str "1RB0LG_0LC1RA_1LE1RD_0RB0RF_0RC1LF_1LA0LE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LA_1RE1LD_0LB0LF_0LC1RF_1RA0RE_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_471_02 : ~halts (TM_from_str "1RB0LG_0LC1RB_1RD1LC_1RA1LE_---0LF_1RD0LD_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LB_1LD1RC_1LA1RE_---0RF_1LD0RD_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_471_03 : ~halts (TM_from_str "1RB0LG_0LC1RC_0RF1RD_0RE0RB_1LF1RD_0LA---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LC_0LF1LD_0LE0LB_1RF1LD_0RA---_1RA0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_471_04 : ~halts (TM_from_str "1RB0LG_0LC1RC_1RA1RD_1LE---_1LF0LF_1RG0LE_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LC_1LA1LD_1RE---_1RF0RF_1LG0RE_1LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_471_05 : ~halts (TM_from_str "1RB0LG_0LC1RC_1RE0RD_1LA0LF_1LF---_0RA1LD_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LC_1LE0LD_1RA0RF_1RF---_0LA1RD_0RD1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_471_06 : ~halts (TM_from_str "1RB0LG_0LC1RD_0RF1LA_0RE---_0RC0LE_1LG1RF_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LD_0LF1RA_0LE---_0LC0RE_1RG1LF_0RA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_471_07 : ~halts (TM_from_str "1RB0LG_0LC1RD_1LD1LC_1RE0LG_---0RF_0RA0RG_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LD_1RD1RC_1LE0RG_---0LF_0LA0LG_1LF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_471_08 : ~halts (TM_from_str "1RB0LG_0LC1RD_1RD1LA_0RE1RB_0LF0RA_0RG---_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LD_1LD1RA_0LE1LB_0RF0LA_0LG---_1RB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_471_09 : ~halts (TM_from_str "1RB0LG_0LC1RE_---1LD_0LE0LB_0RA0LF_1RB1LG_1LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LE_---1RD_0RE0RB_0LA0RF_1LB1RG_1RF1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_471_10 : ~halts (TM_from_str "1RB0LG_0LC1RE_0LD1LC_0RA0RG_1RF0LE_1RD---_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LE_0RD1RC_0LA0LG_1LF0RE_1LD---_0RB0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_471_11 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RF_1LD1RE_1RA1RF_0LA0LE_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_0LD0LF_1RD1LE_1LA1LF_0RA0RE_1RC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_471_12 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RF_1LE0RA_1LF0LA_0LA1RE_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_0LD0LF_1RE0LA_1RF0RA_0RA1LE_0LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_471_13 : ~halts (TM_from_str "1RB0LG_0RC---_0RD1LE_1LC0LE_1RF0RG_1RD1LA_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_0LD1RE_1RC0RE_1LF0LG_1LD1RA_1LF0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_471_14 : ~halts (TM_from_str "1RB0LG_0RC---_0RD1RA_0RE0RF_1LE0LF_0LA0LF_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_0LD1LA_0LE0LF_1RE0RF_0RA0RF_1LE1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_471_15 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RF_1LE1RF_1RD0LD_0LA1LF_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LF_1RE1LF_1LD0RD_0RA1RF_1RA0LC") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_471_16 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RG_1LE1LG_0LF0LD_1RB1LD_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LG_1RE1RG_0RF0RD_1LB1RD_1LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_471_17 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RF_1LE0LG_0RC0LD_1LD1RA_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LF_1RE0RG_0LC0RD_1RD1LA_0RF1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_471_18 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0LA_1LE1RE_1RA1LF_0LD0LC_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD0RA_1RE1LE_1LA1RF_0RD0RC_1LF1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_471_19 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0LA_1LE1RE_1RA1LF_1RA0LC_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD0RA_1RE1LE_1LA1RF_1LA0RC_1LD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_471_20 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0LA_1LE1RE_1RA1LF_1RA0LC_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD0RA_1RE1LE_1LA1RF_1LA0RC_1LF1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_471_21 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0LB_1LE1LF_0LA1LD_0RE0RG_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD0RB_1RE1RF_0RA1RD_0LE0LG_0RC0LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_471_22 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0LF_1RE1LD_1LC0RD_1LA1LD_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD0RF_1LE1RD_1RC0LD_1RA1RD_0RC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_471_23 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0LF_1RE1RF_1LF0LE_1RB0LA_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD0RF_1LE1LF_1RF0RE_1LB0RA_1RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_471_24 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0LG_1RE0LG_1LF1RC_1RG1LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD0RG_1LE0RG_1RF1LC_1LG1RG_1LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
