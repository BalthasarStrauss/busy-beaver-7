(* CTL7D_1598.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1598) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1598_00 : ~halts (TM_from_str "1RB1RE_1LC---_1LD0LC_0RA0LB_0RF0RD_1LB0RG_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1RD0RC_0LA0RB_0LF0LD_1RB0LG_1LC1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1598_01 : ~halts (TM_from_str "1RB1RE_1LC---_1LD0LC_1LE0LA_1RF1RG_1RC1LG_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1RD0RC_1RE0RA_1LF1LG_1LC1RG_0LB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1598_02 : ~halts (TM_from_str "1RB1RE_1LC---_1LD0LC_1RE1LC_1RG0LF_0LE1LF_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1RD0RC_1LE1RC_1LG0RF_0RE1RF_0LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1598_03 : ~halts (TM_from_str "1RB1RE_1LC---_1LE0RD_1RC1LD_0RG1LF_1LA0LG_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1RE0LD_1LC1RD_0LG1RF_1RA0RG_1RD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1598_04 : ~halts (TM_from_str "1RB1RE_1LC---_1LE1LD_0LE1LC_1RF1LG_0RA0LC_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1RE1RD_0RE1RC_1LF1RG_0LA0RC_1LD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1598_05 : ~halts (TM_from_str "1RB1RE_1LC---_1LE1LD_1LC0LD_1RF0LG_0RE1RA_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1RE1RD_1RC0RD_1LF0RG_0LE1LA_0RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1598_06 : ~halts (TM_from_str "1RB1RE_1LC---_1LF0LD_0LE1LG_1RC0RE_0RA0LB_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1RF0RD_0RE1RG_1LC0LE_0LA0RB_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1598_07 : ~halts (TM_from_str "1RB1RE_1LC---_1LF1LD_1RA0LG_1LG1RF_1RG0RD_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1RF1RD_1LA0RG_1RG1LF_1LG0LD_1RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1598_08 : ~halts (TM_from_str "1RB1RE_1LC---_1LG1LD_1LE1LC_1RF0LC_0LC0LG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1RG1RD_1RE1RC_1LF0RC_0RC0RG_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1598_09 : ~halts (TM_from_str "1RB1RE_1LC---_1LG1LD_1LE1LC_1RF0LC_1LA0LG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1RG1RD_1RE1RC_1LF0RC_1RA0RG_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1598_10 : ~halts (TM_from_str "1RB1RE_1LC---_1RA1LD_0LE0LA_1RF0RC_0RE1LG_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1LA1RD_0RE0RA_1LF0LC_0LE1RG_0RD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1598_11 : ~halts (TM_from_str "1RB1RE_1LC---_1RD0LC_0RA1RD_1LF0LD_1LC1LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1LD0RC_0LA1LD_1RF0RD_1RC1RG_0RF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1598_12 : ~halts (TM_from_str "1RB1RE_1LC---_1RD1LC_1LF0LE_1LG1RF_0RC1RA_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1LD1RC_1RF0RE_1RG1LF_0LC1LA_0RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1598_13 : ~halts (TM_from_str "1RB1RE_1LC---_1RD1LC_1RE0RC_1LF1RG_0LA0LF_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1LD1RC_1LE0LC_1RF1LG_0RA0RF_0LC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1598_14 : ~halts (TM_from_str "1RB1RE_1LC---_1RD1LD_0RE1LG_0RF0LC_1RA1LC_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1LD1RD_0LE1RG_0LF0RC_1LA1RC_0LA1RF") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1598_15 : ~halts (TM_from_str "1RB1RE_1LC---_1RE1LD_0LC0LG_0RA1RF_1LC0LA_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1LE1RD_0RC0RG_0LA1LF_1RC0RA_1LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1598_16 : ~halts (TM_from_str "1RB1RE_1LC---_1RE1LD_0LC0LG_0RA1RF_1LC0RA_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1LE1RD_0RC0RG_0LA1LF_1RC0LA_1LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1598_17 : ~halts (TM_from_str "1RB1RE_1LC---_1RE1LD_0LC0LG_1LE1RF_1LC0RA_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1LE1RD_0RC0RG_1RE1LF_1RC0LA_1LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1598_18 : ~halts (TM_from_str "1RB1RE_1LC---_1RE1LD_0LC0RF_0RA0LD_1RG0LD_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1LE1RD_0RC0LF_0LA0RD_1LG0RD_0RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1598_19 : ~halts (TM_from_str "1RB1RE_1LC---_1RE1LD_0LC0RG_0RA1RF_0LC0LG_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1LE1RD_0RC0LG_0LA1LF_0RC0RG_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1598_20 : ~halts (TM_from_str "1RB1RE_1LC---_1RE1LD_0LC0RG_0RA1RF_0LC0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1LE1RD_0RC0LG_0LA1LF_0RC0RG_1LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1598_21 : ~halts (TM_from_str "1RB1RE_1LC---_1RE1LD_0LC0RG_0RA1RF_0LC0LG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1LE1RD_0RC0LG_0LA1LF_0RC0RG_1LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1598_22 : ~halts (TM_from_str "1RB1RE_1LC---_1RE1LD_0LC1LG_0RA0RF_1LB1RA_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1LE1RD_0RC1RG_0LA0LF_1RB1LA_1RD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1598_23 : ~halts (TM_from_str "1RB1RE_1LC0LA_0LD0LC_1RD0RE_1RA0LF_1LF0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0RD0RC_1LD0LE_1LA0RF_1RF0RG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1598_24 : ~halts (TM_from_str "1RB1RE_1LC0LA_0LD0LC_1RD1LB_0LE1RF_0RG---_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0RD0RC_1LD1RB_0RE1LF_0LG---_1RF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
