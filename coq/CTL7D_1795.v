(* CTL7D_1795.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1795) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1795_00 : ~halts (TM_from_str "1RB1RF_1LC---_0RE1LD_0LC0LG_1RE1RF_0RA1LD_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0LE1RD_0RC0RG_1LE1LF_0LA1RD_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1795_01 : ~halts (TM_from_str "1RB1RF_1LC---_0RE1LD_1LE0LF_1RA0LD_0RG0LA_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0LE1RD_1RE0RF_1LA0RD_0LG0RA_1LD0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1795_02 : ~halts (TM_from_str "1RB1RF_1LC---_0RF0LD_0LE1LD_1RC1LE_1RG0LE_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0LF0RD_0RE1RD_1LC1RE_1LG0RE_0RF1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1795_03 : ~halts (TM_from_str "1RB1RF_1LC---_1LD0LC_0RE0LC_0RF1RD_1RA1LG_0LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1RD0RC_0LE0RC_0LF1LD_1LA1RG_0RG0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1795_04 : ~halts (TM_from_str "1RB1RF_1LC---_1LD1RC_1RA0LE_1LC1LE_0RD1RG_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1RD1LC_1LA0RE_1RC1RE_0LD1LG_0LF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1795_05 : ~halts (TM_from_str "1RB1RF_1LC---_1LE0LD_1LC0RG_0RA0LC_0RD0RC_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1RE0RD_1RC0LG_0LA0RC_0LD0LC_0LE1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1795_06 : ~halts (TM_from_str "1RB1RF_1LC---_1LE0LD_1LC0RG_0RA0LF_1LD0RC_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1RE0RD_1RC0LG_0LA0RF_1RD0LC_1LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1795_07 : ~halts (TM_from_str "1RB1RF_1LC---_1LE0LD_1LE1LE_1RA1LC_0RG1RA_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1RE0RD_1RE1RE_1LA1RC_0LG1LA_1LD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1795_08 : ~halts (TM_from_str "1RB1RF_1LC---_1LF0RD_1LE1RD_1RC0LC_1RA0RG_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1RF0LD_1RE1LD_1LC0RC_1LA0LG_1LD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1795_09 : ~halts (TM_from_str "1RB1RF_1LC---_1RA0RD_0LF0LE_1LD0RG_1RC1LE_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1LA0LD_0RF0RE_1RD0LG_1LC1RE_1RE1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1795_10 : ~halts (TM_from_str "1RB1RF_1LC---_1RB1LD_1LE0LC_0RA1LG_1LC1RE_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1LB1RD_1RE0RC_0LA1RG_1RC1LE_0RC0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1795_11 : ~halts (TM_from_str "1RB1RF_1LC---_1RD0LC_1LE0RG_1LF0LF_1LC1LD_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1LD0RC_1RE0LG_1RF0RF_1RC1RD_1LA0LC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1795_12 : ~halts (TM_from_str "1RB1RF_1LC---_1RD0LD_0RE0LA_0RF1RG_1LD0LC_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1LD0RD_0LE0RA_0LF1LG_1RD0RC_1LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1795_13 : ~halts (TM_from_str "1RB1RF_1LC---_1RD1LC_0RF0LE_0LC1LE_1RG0LC_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1LD1RC_0LF0RE_0RC1RE_1LG0RC_1RD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1795_14 : ~halts (TM_from_str "1RB1RF_1LC---_1RD1LC_0RF1LE_0RE0LC_1RG1RE_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1LD1RC_0LF1RE_0LE0RC_1LG1LE_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1795_15 : ~halts (TM_from_str "1RB1RF_1LC---_1RE0LD_0LC0LG_0LA0RA_1LD1RC_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1LE0RD_0RC0RG_0RA0LA_1RD1LC_0LB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1795_16 : ~halts (TM_from_str "1RB1RF_1LC---_1RE0LD_0RB0LC_0LA1LD_0RA1RG_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1LE0RD_0LB0RC_0RA1RD_0LA1LG_0RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1795_17 : ~halts (TM_from_str "1RB1RF_1LC---_1RE0LD_1LC0LC_0RG1LF_0RD1LE_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1LE0RD_1RC0RC_0LG1RF_0LD1RE_1RD0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1795_18 : ~halts (TM_from_str "1RB1RF_1LC---_1RE1LD_1LE1RE_1RA0LC_1RG0RE_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1LE1RD_1RE1LE_1LA0RC_1LG0LE_0RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1795_19 : ~halts (TM_from_str "1RB1RF_1LC---_1RF0LD_1RE0LC_1LD0LC_0RA0RG_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1LF0RD_1LE0RC_1RD0RC_0LA0LG_1RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1795_20 : ~halts (TM_from_str "1RB1RF_1LC---_1RF0LD_1RE0LC_1LD0LG_0RA0RE_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1LF0RD_1LE0RC_1RD0RG_0LA0LE_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1795_21 : ~halts (TM_from_str "1RB1RF_1LC---_1RF0LD_1RE0LC_1LD1LD_0RA1RG_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1LF0RD_1LE0RC_1RD1RD_0LA1LG_0RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1795_22 : ~halts (TM_from_str "1RB1RF_1LC0LA_---0LD_1RE0LE_0RF1LC_1LG1RE_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_---0RD_1LE0RE_0LF1RC_1RG1LE_1LB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1795_23 : ~halts (TM_from_str "1RB1RF_1LC0LA_---0LD_1RE0LE_1RF1LC_1LB0LG_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_---0RD_1LE0RE_1LF1RC_1RB0RG_1LE0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1795_24 : ~halts (TM_from_str "1RB1RF_1LC0LA_---0LD_1RE0LG_1LA1RG_1LB0LE_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_---0RD_1LE0RG_1RA1LG_1RB0RE_0LE1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
