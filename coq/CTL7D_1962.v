(* CTL7D_1962.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1962) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1962_00 : ~halts (TM_from_str "1RB1RG_0LB1RC_1RD0RA_1LE0LC_1LF0LF_1RC0LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB1LC_1LD0LA_1RE0RC_1RF0RF_1LC0RE_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1962_01 : ~halts (TM_from_str "1RB1RG_0LB1RC_1RD0RF_1LE0LA_1LF0LF_1RC0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB1LC_1LD0LF_1RE0RA_1RF0RF_1LC0RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1962_02 : ~halts (TM_from_str "1RB1RG_0LB1RC_1RD0RF_1LE0RA_1LF0LF_1RC0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB1LC_1LD0LF_1RE0LA_1RF0RF_1LC0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1962_03 : ~halts (TM_from_str "1RB1RG_0LC---_---0RD_1LE1RA_1LF0LF_1RA0LE_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_---0LD_1RE1LA_1RF0RF_1LA0RE_1RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1962_04 : ~halts (TM_from_str "1RB1RG_0LC---_---0RD_1LE1RA_1LF0LF_1RA0LE_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_---0LD_1RE1LA_1RF0RF_1LA0RE_1RG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1962_05 : ~halts (TM_from_str "1RB1RG_0LC---_---1LD_1LE0LD_1LF0LF_1RA1LF_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_---1RD_1RE0RD_1RF0RF_1LA1RF_1LF0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1962_06 : ~halts (TM_from_str "1RB1RG_0LC---_---1LD_1LE0LD_1RF0RC_1RA1LF_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_---1RD_1RE0RD_1LF0LC_1LA1RF_1LF0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1962_07 : ~halts (TM_from_str "1RB1RG_0LC---_0LD1LC_1RE0LE_0RF1LA_1LG0RC_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_0RD1RC_1LE0RE_0LF1RA_1RG0LC_1RC1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1962_08 : ~halts (TM_from_str "1RB1RG_0LC---_0LF0RD_1LE1RA_1LF0RB_1RA0LE_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_0RF0LD_1RE1LA_1RF0LB_1LA0RE_1RG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1962_09 : ~halts (TM_from_str "1RB1RG_0LC---_0RF0RD_1LE0LC_1LF0LF_1RA0LE_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_0LF0LD_1RE0RC_1RF0RF_1LA0RE_1RG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1962_10 : ~halts (TM_from_str "1RB1RG_0LC---_0RF1LD_1LE0LC_1LC0LA_1RF0RG_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_0LF1RD_1RE0RC_1RC0RA_1LF0LG_1LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1962_11 : ~halts (TM_from_str "1RB1RG_0LC---_0RF1LD_1LE0LD_1LC0RC_1RA1LF_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_0LF1RD_1RE0RD_1RC0LC_1LA1RF_1LF0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1962_12 : ~halts (TM_from_str "1RB1RG_0LC---_0RF1LD_1LE0LD_1LC1LE_1RA1LF_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_0LF1RD_1RE0RD_1RC1RE_1LA1RF_1LF0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1962_13 : ~halts (TM_from_str "1RB1RG_0LC---_1LD0RB_1LE0LD_1RF1LE_1RA1LF_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_1RD0LB_1RE0RD_1LF1RE_1LA1RF_1LF0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1962_14 : ~halts (TM_from_str "1RB1RG_0LC---_1LD1LC_0RE1RA_1RA0LF_1RD0LA_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_1RD1RC_0LE1LA_1LA0RF_1LD0RA_1RF1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1962_15 : ~halts (TM_from_str "1RB1RG_0LC---_1LD1RC_1LE0LC_1LF0LE_0RG1RA_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_1RD1LC_1RE0RC_1RF0RE_0LG1LA_1RE1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1962_16 : ~halts (TM_from_str "1RB1RG_0LC---_1LF1LD_1LE0LF_1LC1LG_1RG1LC_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_1RF1RD_1RE0RF_1RC1RG_1LG1RC_0LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1962_17 : ~halts (TM_from_str "1RB1RG_0LC---_1LF1LD_1LE0LF_1LC1RC_1RG1LC_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_1RF1RD_1RE0RF_1RC1LC_1LG1RC_0LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1962_18 : ~halts (TM_from_str "1RB1RG_0LC---_1LF1LD_1LE1RG_1LC1RA_1RA0LC_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_1RF1RD_1RE1LG_1RC1LA_1LA0RC_1RG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1962_19 : ~halts (TM_from_str "1RB1RG_0LC---_1LF1LD_1LE1RG_1LC1RA_1RD0LC_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_1RF1RD_1RE1LG_1RC1LA_1LD0RC_1RC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1962_20 : ~halts (TM_from_str "1RB1RG_0LC---_1RD0LD_0RE1LC_1LB1RF_1RA0RE_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_1LD0RD_0LE1RC_1RB1LF_1LA0LE_1LF0LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1962_21 : ~halts (TM_from_str "1RB1RG_0LC---_1RD0RC_1LE0RG_0LF1LD_1RC0LD_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_1LD0LC_1RE0LG_0RF1RD_1LC0RD_0RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1962_22 : ~halts (TM_from_str "1RB1RG_0LC---_1RE0LD_1LC0RE_1LF0RC_1RA0LE_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_1LE0RD_1RC0LE_1RF0LC_1LA0RE_0LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1962_23 : ~halts (TM_from_str "1RB1RG_0LC---_1RE0LD_1LC0RE_1LF0RC_1RA0LE_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_1LE0RD_1RC0LE_1RF0LC_1LA0RE_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1962_24 : ~halts (TM_from_str "1RB1RG_0LC---_1RG0LD_1RE1LD_0LF1LE_0RG1LC_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_1LG0RD_1LE1RD_0RF1RE_0LG1RC_1LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
