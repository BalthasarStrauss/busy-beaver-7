(* CTL7D_1904.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1904) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1904_00 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RF0LD_1RE0LC_1LD---_1LB0LD_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_1LF0RD_1LE0RC_1RD---_1RB0RD_0LD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1904_01 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RG0LD_1LE0LG_1RA0RC_0RE---_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_1LG0RD_1RE0RG_1LA0LC_0LE---_0RG0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1904_02 : ~halts (TM_from_str "1RB1RF_1RC---_0LC0RD_1LE1RA_1LF0LF_0LG0LE_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_0RC0LD_1RE1LA_1RF0RF_0RG0RE_1LG0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1904_03 : ~halts (TM_from_str "1RB1RF_1RC---_0LD0LE_0RF0RE_1LC0LE_1LG1RD_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_0RD0RE_0LF0LE_1RC0RE_1RG1LD_1LG1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1904_04 : ~halts (TM_from_str "1RB1RF_1RC---_0LD0RE_0LG1LC_0RG1RF_1LD0RA_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_0RD0LE_0RG1RC_0LG1LF_1RD0LA_1LE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1904_05 : ~halts (TM_from_str "1RB1RF_1RC---_0LD1LE_1RD0LC_1LF1LD_1RG0LE_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_0RD1RE_1LD0RC_1RF1RD_1LG0RE_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1904_06 : ~halts (TM_from_str "1RB1RF_1RC---_0RD0LC_1LE1LF_0LF0LG_0RA1LE_0LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_0LD0RC_1RE1RF_0RF0RG_0LA1RE_0RE1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1904_07 : ~halts (TM_from_str "1RB1RF_1RC---_0RD0LD_0LE0LG_1LF0LC_0RA0LC_1RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_0LD0RD_0RE0RG_1RF0RC_0LA0RC_1LF1RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1904_08 : ~halts (TM_from_str "1RB1RF_1RC---_0RD1RA_1LE0RB_0LE0LA_1LC1LG_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_0LD1LA_1RE0LB_0RE0RA_1RC1RG_0RF0RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1904_09 : ~halts (TM_from_str "1RB1RF_1RC---_0RD1RG_1LE1RC_1LF1LG_0RD1LD_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_0LD1LG_1RE1LC_1RF1RG_0LD1RD_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1904_10 : ~halts (TM_from_str "1RB1RF_1RC---_1LC1LD_1LE0LD_1RF0RC_0RC1RG_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RC1RD_1RE0RD_1LF0LC_0LC1LG_0LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1904_11 : ~halts (TM_from_str "1RB1RF_1RC---_1LC1LD_1LE0LD_1RF1LE_0RC1RG_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RC1RD_1RE0RD_1LF1RE_0LC1LG_0LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1904_12 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0LC_1RA0LE_0RB0LF_1RG1LE_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD0RC_1LA0RE_0LB0RF_1LG1RE_0LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1904_13 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0LE_0RA1LC_1LC0LD_1LD1RG_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD0RE_0LA1RC_1RC0RD_1RD1LG_1RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1904_14 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0LE_1RF0LC_0LC0RF_1RG0RD_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD0RE_1LF0RC_0RC0LF_1LG0LD_0LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1904_15 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0LE_1RF0LC_0LC0RF_1RG0RD_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD0RE_1LF0RC_0RC0LF_1LG0LD_0LA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1904_16 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0RD_0LE1LC_1RF0LD_0RE1RG_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD0LD_0RE1RC_1LF0RD_0LE1LG_1RG0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1904_17 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0RE_0LA1LD_0RD1RA_1RG0RE_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD0LE_0RA1RD_0LD1LA_1LG0LE_0LD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1904_18 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0RE_0LA1LD_1RB1RA_1RG0RE_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD0LE_0RA1RD_1LB1LA_1LG0LE_0LD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1904_19 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0RG_1LE0LE_1LF0LD_1RF0RA_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD0LG_1RE0RE_1RF0RD_1LF0LA_0RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1904_20 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1LC_0LE0LD_1RE0RF_1LB0RG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1RC_0RE0RD_1LE0LF_1RB0LG_1LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1904_21 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1LC_0LE0LD_1RE0RF_1RG0LC_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1RC_0RE0RD_1LE0LF_1LG0RC_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1904_22 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1LC_0LE0LD_1RF0RG_1RE1RG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1RC_0RE0RD_1LF0LG_1LE1LG_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1904_23 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1LC_0RA1LE_0RC0LE_0RG1RA_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1RC_0LA1RE_0LC0RE_0LG1LA_1LC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1904_24 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1LC_1LF1LE_1LD0LE_0RG1RG_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1RC_1RF1RE_1RD0RE_0LG1LG_1RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
