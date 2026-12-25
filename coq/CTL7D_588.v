(* CTL7D_588.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 588) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_588_00 : ~halts (TM_from_str "1RB0RD_1LC---_0LD1LC_0RE0LE_1RF0LC_1RA0RG_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD1RC_0LE0RE_1LF0RC_1LA0LG_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_588_01 : ~halts (TM_from_str "1RB0RD_1LC---_0LE1LD_1LC1RG_1RF0LC_0RE0RA_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RE1RD_1RC1LG_1LF0RC_0LE0LA_1RE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_588_02 : ~halts (TM_from_str "1RB0RD_1LC---_0RE1LD_1LE0LC_1RF0LG_0LA1RA_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0LE1RD_1RE0RC_1LF0RG_0RA1LA_0RD1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_588_03 : ~halts (TM_from_str "1RB0RD_1LC---_0RE1LD_1LE0LC_1RF0LG_1RA1RA_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0LE1RD_1RE0RC_1LF0RG_1LA1LA_0RD1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_588_04 : ~halts (TM_from_str "1RB0RD_1LC---_1LA1RC_1LE1RD_0LA1LF_1LA1LG_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1RA1LC_1RE1LD_0RA1RF_1RA1RG_1RD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_588_05 : ~halts (TM_from_str "1RB0RD_1LC---_1LA1RC_1LE1RD_0LA1LF_1LE1LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1RA1LC_1RE1LD_0RA1RF_1RE1RG_1RA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_588_06 : ~halts (TM_from_str "1RB0RD_1LC---_1LD0RC_0LE1LD_1RF0LF_0RG1LA_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1RD0LC_0RE1RD_1LF0RF_0LG1RA_1RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_588_07 : ~halts (TM_from_str "1RB0RD_1LC---_1LD1LC_0RE0LB_1RG1RF_1RA0RE_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1RD1RC_0LE0RB_1LG1LF_1LA0LE_0LC1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_588_08 : ~halts (TM_from_str "1RB0RD_1LC---_1LD1LC_0RE0LB_1RG1RF_1RA0RE_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1RD1RC_0LE0RB_1LG1LF_1LA0LE_1RD1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_588_09 : ~halts (TM_from_str "1RB0RD_1LC---_1LD1LC_1RE0LB_0RC1LF_1RA0RG_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1RD1RC_1LE0RB_0LC1RF_1LA0LG_1LE1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_588_10 : ~halts (TM_from_str "1RB0RD_1LC---_1LD1RA_1RE0LF_1LD1RG_0RB0LD_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1RD1LA_1LE0RF_1RD1LG_0LB0RD_0LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_588_11 : ~halts (TM_from_str "1RB0RD_1LC---_1LE0LD_1LC1LE_1RF0LD_0RC0RG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1RE0RD_1RC1RE_1LF0RD_0LC0LG_1LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_588_12 : ~halts (TM_from_str "1RB0RD_1LC---_1LE1LD_0LE1RE_0RF0LG_1LB1RA_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1RE1RD_0RE1LE_0LF0RG_1RB1LA_1RD0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_588_13 : ~halts (TM_from_str "1RB0RD_1LC---_1LE1RA_1LE1RC_1LF0LG_0RD0LE_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1RE1LA_1RE1LC_1RF0RG_0LD0RE_0RC1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_588_14 : ~halts (TM_from_str "1RB0RD_1LC---_1LE1RD_0RF0LE_1LG0LD_1LB0RG_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1RE1LD_0LF0RE_1RG0RD_1RB0LG_1LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_588_15 : ~halts (TM_from_str "1RB0RD_1LC---_1LG0LD_0RE1LF_1RF1LG_1RA0LC_1LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1RG0RD_0LE1RF_1LF1RG_1LA0RC_1RF0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_588_16 : ~halts (TM_from_str "1RB0RD_1LC---_1RD1RC_0LE1LD_1RF0LF_0RG1LA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1LD1LC_0RE1RD_1LF0RF_0LG1RA_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_588_17 : ~halts (TM_from_str "1RB0RD_1LC---_1RE0LD_1LC0LF_0RA1RC_1LE1LG_1RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1LE0RD_1RC0RF_0LA1LC_1RE1RG_1LE1RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_588_18 : ~halts (TM_from_str "1RB0RD_1LC---_1RE1LD_0RE0LG_1RA1RF_0RC1LA_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1LE1RD_0LE0RG_1LA1LF_0LC1RA_1RC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_588_19 : ~halts (TM_from_str "1RB0RD_1LC---_1RE1RA_1RC0LD_1RF1RA_1LG1RF_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1LE1LA_1LC0RD_1LF1LA_1RG1LF_1RD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_588_20 : ~halts (TM_from_str "1RB0RD_1LC---_1RF0LD_1LE1LC_1LC1RD_0RB0RG_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1LF0RD_1RE1RC_1RC1LD_0LB0LG_1LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_588_21 : ~halts (TM_from_str "1RB0RD_1LC---_1RF1RA_1RE0LD_1RC1RA_1LG1RF_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1LF1LA_1LE0RD_1LC1LA_1RG1LF_1RD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_588_22 : ~halts (TM_from_str "1RB0RD_1LC0LA_0LD1LC_1RE0LE_1RB0LF_0LG0RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RA_0RD1RC_1LE0RE_1LB0RF_0RG0LB_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_588_23 : ~halts (TM_from_str "1RB0RD_1LC0LB_---0LD_0LE0LD_1LF0RA_1RG0LF_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RB_---0RD_0RE0RD_1RF0LA_1LG0RF_0LA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_588_24 : ~halts (TM_from_str "1RB0RD_1LC0LB_---0LD_0LE0LD_1LF0RA_1RG0LF_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RB_---0RD_0RE0RD_1RF0LA_1LG0RF_1LD0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
