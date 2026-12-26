(* CTL7D_1126.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1126) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1126_00 : ~halts (TM_from_str "1RB1LE_1LC1RG_1RD0LB_0RE0RC_1LF0LC_1LA0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LG_1LD0RB_0LE0LC_1RF0RC_1RA0RC_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1126_01 : ~halts (TM_from_str "1RB1LE_1LC1RG_1RD0LB_0RE0RC_1LF0LC_1LA1RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LG_1LD0RB_0LE0LC_1RF0RC_1RA1LA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1126_02 : ~halts (TM_from_str "1RB1LE_1LC1RG_1RD0RD_1RA1LD_---0LF_1RG0LG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LG_1LD0LD_1LA1RD_---0RF_1LG0RG_0LB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1126_03 : ~halts (TM_from_str "1RB1LE_1LC1RG_1RE0LD_1LC0LC_1RA0RF_1RE0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LG_1LE0RD_1RC0RC_1LA0LF_1LE0LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1126_04 : ~halts (TM_from_str "1RB1LE_1RC---_0LD0RE_0LE1LD_0RF1LG_0LA0LD_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_0RD0LE_0RE1RD_0LF1RG_0RA0RD_1LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1126_05 : ~halts (TM_from_str "1RB1LE_1RC---_0LD1RD_1RF1LA_1LC0LG_1RC1RE_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_0RD1LD_1LF1RA_1RC0RG_1LC1LE_1RE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1126_06 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0LD_1LD0LE_1RF0LA_0RA1RG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_0LD0RD_1RD0RE_1LF0RA_0LA1LG_0LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1126_07 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0LD_0RF0LA_1LD0LG_0RG1RG_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1RD0RD_0LF0RA_1RD0RG_0LG1LG_1LB1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1126_08 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0LD_1RE0LC_1RF0RD_1LC0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1RD0RD_1LE0RC_1LF0LD_1RC0LG_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1126_09 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0LD_1RE0LC_1RF0RD_1LG0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1RD0RD_1LE0RC_1LF0LD_1RG0LG_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1126_10 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0LF_1LA0LE_0LF0RF_1RG0LG_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1RD0RF_1RA0RE_0RF0LF_1LG0RG_1LD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1126_11 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0LF_1LA0LE_1RG0RF_1RG0LG_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1RD0RF_1RA0RE_1LG0LF_1LG0RG_1LD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1126_12 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RA_1LA0LE_0LF0RF_1RG0LG_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1RD0LA_1RA0RE_0RF0LF_1LG0RG_1LD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1126_13 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RC_1RG0LA_1RE0LF_1LB0LG_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1RD0LC_1LG0RA_1LE0RF_1RB0RG_0RE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1126_14 : ~halts (TM_from_str "1RB1LE_1RC---_1LD1RD_1RF0LA_1LD0LA_1RE1RG_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1RD1LD_1LF0RA_1RD0RA_1LE1LG_1LC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1126_15 : ~halts (TM_from_str "1RB1LE_1RC---_1LD1RG_1RE0LD_1LF0RC_0LG0LF_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1RD1LG_1LE0RD_1RF0LC_0RG0RF_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1126_16 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0LA_1LA0RC_0LG0LF_0RC1LF_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD0RA_1RA0LC_0RG0RF_0LC1RF_1RD0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1126_17 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0LF_1RE0RC_0RF0LA_1LG1RB_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD0RF_1LE0LC_0LF0RA_1RG1LB_1RD1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1126_18 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0LF_1RE0RF_1LA0LA_1RG1LF_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD0RF_1LE0LF_1RA0RA_1LG1RF_1LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1126_19 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0LG_1LA0RB_1RG1RF_0LD1LC_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD0RG_1RA0LB_1LG1LF_0RD1RC_1LE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1126_20 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RF_0LE1RF_1LG0LA_1LD0RG_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD0LF_0RE1LF_1RG0RA_1RD0LG_0RA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1126_21 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RG_0RE1RF_1LF1RF_0LG0LA_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD0LG_0LE1LF_1RF1LF_0RG0RA_0LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1126_22 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RG_1LA0RE_0RG0LF_1RB0LE_0LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD0LG_1RA0LE_0LG0RF_1LB0RE_0RB1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1126_23 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RG_1LA0RE_1RC0LF_1RB0LE_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD0LG_1RA0LE_1LC0RF_1LB0RE_0RE1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1126_24 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RG_1LA0RE_1RC0LF_1RB0LE_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD0LG_1RA0LE_1LC0RF_1LB0RE_0LB1LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
