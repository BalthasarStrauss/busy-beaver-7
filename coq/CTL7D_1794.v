(* CTL7D_1794.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1794) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1794_00 : ~halts (TM_from_str "1RB1RF_1LB1LC_0RD1RG_1RA0LE_1LD0LD_1RC---_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RB1RC_0LD1LG_1LA0RE_1RD0RD_1LC---_0RA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1794_01 : ~halts (TM_from_str "1RB1RF_1LB1RC_0RF1LD_---0LE_1RC0LC_1LG1RC_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RB1LC_0LF1RD_---0RE_1LC0RC_1RG1LC_0RA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1794_02 : ~halts (TM_from_str "1RB1RF_1LC---_---0LD_1RE0LE_0RF1LC_1LG1RE_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_---0RD_1LE0RE_0LF1RC_1RG1LE_0RA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1794_03 : ~halts (TM_from_str "1RB1RF_1LC---_---1LD_1LE0LA_1RA1LG_1LC1RE_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_---1RD_1RE0RA_1LA1RG_1RC1LE_0RC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1794_04 : ~halts (TM_from_str "1RB1RF_1LC---_0LA0LD_0LE1LD_1RC1LE_0RG1RG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0RA0RD_0RE1RD_1LC1RE_0LG1LG_1LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1794_05 : ~halts (TM_from_str "1RB1RF_1LC---_0LA1LD_1RC1LE_0LD1LB_0RA0RG_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0RA1RD_1LC1RE_0RD1RB_0LA0LG_1RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1794_06 : ~halts (TM_from_str "1RB1RF_1LC---_0LD0LC_0RE1LG_1RD1LF_1RA0RE_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0RD0RC_0LE1RG_1LD1RF_1LA0LE_1RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1794_07 : ~halts (TM_from_str "1RB1RF_1LC---_0LD0LC_1LE1LC_1RA0RC_0RG0LE_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0RD0RC_1RE1RC_1LA0LC_0LG0RE_0LE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1794_08 : ~halts (TM_from_str "1RB1RF_1LC---_0LD0LC_1RE0LA_1RD1LF_1LD0RG_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0RD0RC_1LE0RA_1LD1RF_1RD0LG_0LC1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1794_09 : ~halts (TM_from_str "1RB1RF_1LC---_0LD0LC_1RE0LA_1RD1LF_1LD0RG_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0RD0RC_1LE0RA_1LD1RF_1RD0LG_1LE1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1794_10 : ~halts (TM_from_str "1RB1RF_1LC---_0LD0RC_1LE0RG_1RA0LC_0RG0RD_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0RD0LC_1RE0LG_1LA0RC_0LG0LD_1RC1LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1794_11 : ~halts (TM_from_str "1RB1RF_1LC---_0LD0RD_1LE1LD_0RF0LE_1LC1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0RD0LD_1RE1RD_0LF0RE_1RC1LG_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1794_12 : ~halts (TM_from_str "1RB1RF_1LC---_0LD1LC_1LE0RF_1RD0LG_1LD1RA_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0RD1RC_1RE0LF_1LD0RG_1RD1LA_0LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1794_13 : ~halts (TM_from_str "1RB1RF_1LC---_0LD1LC_1LE1LD_0RA0LC_0RE1RG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0RD1RC_1RE1RD_0LA0RC_0LE1LG_1RD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1794_14 : ~halts (TM_from_str "1RB1RF_1LC---_0LD1LC_1RE1LE_1RA0RA_1LG1RD_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0RD1RC_1LE1RE_1LA0LA_1RG1LD_1LB0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1794_15 : ~halts (TM_from_str "1RB1RF_1LC---_0LD1LD_1RE0LG_0RF1RA_1LD0RC_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0RD1RD_1LE0RG_0LF1LA_1RD0LC_0LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1794_16 : ~halts (TM_from_str "1RB1RF_1LC---_0LD1LD_1RE0LG_0RF1RA_1LD1RE_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0RD1RD_1LE0RG_0LF1LA_1RD1LE_0LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1794_17 : ~halts (TM_from_str "1RB1RF_1LC---_0LE0LD_1LC1RD_0RF1RA_1LG1RE_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0RE0RD_1RC1LD_0LF1LA_1RG1LE_1RE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1794_18 : ~halts (TM_from_str "1RB1RF_1LC---_0LE1LD_1RE0RA_1LG1LF_1LE0RD_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0RE1RD_1LE0LA_1RG1RF_1RE0LD_0RA1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1794_19 : ~halts (TM_from_str "1RB1RF_1LC---_0LF1LD_1LE1LC_0LB0LF_1LG0RE_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0RF1RD_1RE1RC_0RB0RF_1RG0LE_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1794_20 : ~halts (TM_from_str "1RB1RF_1LC---_0RA1LD_1RC1LE_0LD1LB_0RA0RG_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0LA1RD_1LC1RE_0RD1RB_0LA0LG_1RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1794_21 : ~halts (TM_from_str "1RB1RF_1LC---_0RD0LC_1LB1LE_0RA1RA_1RG1RE_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0LD0RC_1RB1RE_0LA1LA_1LG1LE_1RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1794_22 : ~halts (TM_from_str "1RB1RF_1LC---_0RE0LD_1RE0LC_1LD0RA_0RG0RD_0LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0LE0RD_1LE0RC_1RD0LA_0LG0LD_0RB1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1794_23 : ~halts (TM_from_str "1RB1RF_1LC---_0RE1LD_0LC0LG_1RE1RF_0RA1LD_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0LE1RD_0RC0RG_1LE1LF_0LA1RD_1RD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1794_24 : ~halts (TM_from_str "1RB1RF_1LC---_0RE1LD_0LC0LG_1RE1RF_0RA1LD_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0LE1RD_0RC0RG_1LE1LF_0LA1RD_1RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
