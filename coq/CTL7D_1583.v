(* CTL7D_1583.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1583) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1583_00 : ~halts (TM_from_str "1RB1RE_0LB0RC_1LD1RB_0LE---_0RF0LG_1RA1RD_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB0LC_1RD1LB_0RE---_0LF0RG_1LA1LD_1LF0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1583_01 : ~halts (TM_from_str "1RB1RE_0LB1LC_0LD0RD_1RE0LE_1RF0LG_1LB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB1RC_0RD0LD_1LE0RE_1LF0RG_1RB1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1583_02 : ~halts (TM_from_str "1RB1RE_0LB1LC_0LD1LC_1RE0LE_1RF0LG_1LC1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB1RC_0RD1RC_1LE0RE_1LF0RG_1RC1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1583_03 : ~halts (TM_from_str "1RB1RE_0LB1LC_0LD1LC_1RE0LE_1RF0LG_1RB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB1RC_0RD1RC_1LE0RE_1LF0RG_1LB1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1583_04 : ~halts (TM_from_str "1RB1RE_0LB1RC_1LD---_1RA1RA_1LF0RD_1RA0LG_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB1LC_1RD---_1LA1LA_1RF0LD_1LA0RG_0LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1583_05 : ~halts (TM_from_str "1RB1RE_0LB1RC_1LD---_1RA1RA_1LF0RD_1RA0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB1LC_1RD---_1LA1LA_1RF0LD_1LA0RG_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1583_06 : ~halts (TM_from_str "1RB1RE_0LB1RC_1LD---_1RA1RA_1LF0RD_1RG0LG_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB1LC_1RD---_1LA1LA_1RF0LD_1LG0RG_0LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1583_07 : ~halts (TM_from_str "1RB1RE_0LB1RC_1LD---_1RA1RA_1LF0RD_1RG0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB1LC_1RD---_1LA1LA_1RF0LD_1LG0RG_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1583_08 : ~halts (TM_from_str "1RB1RE_0LB1RC_1RD---_1RE0LG_1LF0RF_1RA1LD_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB1LC_1LD---_1LE0RG_1RF0LF_1LA1RD_0RA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1583_09 : ~halts (TM_from_str "1RB1RE_0LB1RC_1RD0RA_1LA0LC_---1LF_1LG0LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB1LC_1LD0LA_1RA0RC_---1RF_1RG0RG_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1583_10 : ~halts (TM_from_str "1RB1RE_0LC---_0RA0LD_1LC0LF_0RF0RD_1LD0RG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_0LA0RD_1RC0RF_0LF0LD_1RD0LG_0LC0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1583_11 : ~halts (TM_from_str "1RB1RE_0LC---_0RA0LD_1LC0LF_0RF0RD_1LD0RG_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_0LA0RD_1RC0RF_0LF0LD_1RD0LG_0LC1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1583_12 : ~halts (TM_from_str "1RB1RE_0LC---_0RA1LD_1RA1LF_0RD0LF_1RG1LG_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_0LA1RD_1LA1RF_0LD0RF_1LG1RG_0LE1RC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1583_13 : ~halts (TM_from_str "1RB1RE_0LC---_1LD0RB_0LE0LG_0RF1RC_1RA0LC_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_1RD0LB_0RE0RG_0LF1LC_1LA0RC_1RF0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1583_14 : ~halts (TM_from_str "1RB1RE_0LC---_1LD1LC_0RA0LG_0RD1RF_0LF1RA_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_1RD1RC_0LA0RG_0LD1LF_0RF1LA_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1583_15 : ~halts (TM_from_str "1RB1RE_0LC---_1LD1LC_0RA0LG_0RD1RF_1RB1RA_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_1RD1RC_0LA0RG_0LD1LF_1LB1LA_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1583_16 : ~halts (TM_from_str "1RB1RE_0LC---_1LD1LC_0RE0LG_1LC1RF_0RD1RA_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_1RD1RC_0LE0RG_1RC1LF_0LD1LA_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1583_17 : ~halts (TM_from_str "1RB1RE_0LC---_1LD1LC_0RE0LG_1RB1RF_0RD1RA_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_1RD1RC_0LE0RG_1LB1LF_0LD1LA_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1583_18 : ~halts (TM_from_str "1RB1RE_0LC---_1LD1LC_0RE0LG_1RG1RF_0RD1RA_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_1RD1RC_0LE0RG_1LG1LF_0LD1LA_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1583_19 : ~halts (TM_from_str "1RB1RE_0LC---_1LD1LC_0RE1LF_1RG0RD_1RG0LF_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_1RD1RC_0LE1RF_1LG0LD_1LG0RF_1LC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1583_20 : ~halts (TM_from_str "1RB1RE_0LC---_1LD1LD_0LE0LG_0RF1RC_1RA0LC_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_1RD1RD_0RE0RG_0LF1LC_1LA0RC_1RF0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1583_21 : ~halts (TM_from_str "1RB1RE_0LC---_1LD1LD_1RA1LG_0RF1RA_1RC0RG_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_1RD1RD_1LA1RG_0LF1LA_1LC0LG_1RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1583_22 : ~halts (TM_from_str "1RB1RE_0LC---_1LD1RD_0LE0LF_1RG0RF_1LC0RC_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_1RD1LD_0RE0RF_1LG0LF_1RC0LC_0LA0LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1583_23 : ~halts (TM_from_str "1RB1RE_0LC---_1LE1LD_0LE0LC_1RF1RC_0RG0RD_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_1RE1RD_0RE0RC_1LF1LC_0LG0LD_1LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1583_24 : ~halts (TM_from_str "1RB1RE_0LC---_1LG1LD_1RA0LF_1LF1RG_1LC0RE_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_1RG1RD_1LA0RF_1RF1LG_1RC0LE_1LF0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
