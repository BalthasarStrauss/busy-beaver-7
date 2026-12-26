(* CTL7D_1969.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1969) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1969_00 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0RF_0LE0LC_1RE0RF_1LC1RA_1LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1RD0LF_0RE0RC_1LE0LF_1RC1LA_1RG0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1969_01 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0RF_1LE0LC_1RA1RD_1LC1RA_1LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1RD0LF_1RE0RC_1LA1LD_1RC1LA_1RG0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1969_02 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0RG_1LE1LF_1RC0RF_1RA0LC_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1RD0LG_1RE1RF_1LC0LF_1LA0RC_1RC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1969_03 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1LF_0LE0LB_0RF1LC_1RA0LA_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1RD1RF_0RE0RB_0LF1RC_1LA0RA_1RE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1969_04 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RA_1LE1LD_0LF0LE_0RA1RD_1LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1RD1LA_1RE1RD_0RF0RE_0LA1LD_1RG1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1969_05 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RA_1LE1LD_0RF0LE_0LD1RB_1LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1RD1LA_1RE1RD_0LF0RE_0RD1LB_1RG1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1969_06 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RA_1LE1LD_1LF0LE_0RA0LE_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1RD1LA_1RE1RD_1RF0RE_0LA0RE_1LA1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1969_07 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RC_1LE0RF_0LA0LD_1LD1RA_0LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1RD1LC_1RE0LF_0RA0RD_1RD1LA_0RG0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1969_08 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RD_0LE0LC_1RE0RF_1LC1RA_1LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1RD1LD_0RE0RC_1LE0LF_1RC1LA_1RG0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1969_09 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RD_1LE0LC_0RA0LF_0RD0RG_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1RD1LD_1RE0RC_0LA0RF_0LD0LG_1RF1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1969_10 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RE_0LE0LG_0RA1RF_1LG0LA_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1RD1LE_0RE0RG_0LA1LF_1RG0RA_0LF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1969_11 : ~halts (TM_from_str "1RB1RG_0RC---_1RD0LD_0RE1RA_1LF1RE_0LE0LA_0LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1LD0RD_0LE1LA_1RF1LE_0RE0RA_0RF0LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1969_12 : ~halts (TM_from_str "1RB1RG_0RC---_1RD0LD_0RE1RA_1LF1RE_1LF0LA_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1LD0RD_0LE1LA_1RF1LE_1RF0RA_0RF0RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1969_13 : ~halts (TM_from_str "1RB1RG_0RC---_1RD0LD_0RE1RA_1LF1RE_1LF0LA_0LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1LD0RD_0LE1LA_1RF1LE_1RF0RA_0RF0LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1969_14 : ~halts (TM_from_str "1RB1RG_0RC---_1RD0LF_1RE0RG_1LF1RG_0LC1LF_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1LD0RF_1LE0LG_1RF1LG_0RC1RF_0LD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1969_15 : ~halts (TM_from_str "1RB1RG_0RC---_1RD0RA_1LE0RF_0RG0LF_0LA0LE_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1LD0LA_1RE0LF_0LG0RF_0RA0RE_1LD1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1969_16 : ~halts (TM_from_str "1RB1RG_0RC---_1RD0RF_1LE0RG_1LC1LF_1RA0LD_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1LD0LF_1RE0LG_1RC1RF_1LA0RD_1RD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1969_17 : ~halts (TM_from_str "1RB1RG_0RC---_1RD0RF_1LE1LE_1RA1LF_1LE0LD_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1LD0LF_1RE1RE_1LA1RF_1RE0RD_0LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1969_18 : ~halts (TM_from_str "1RB1RG_0RC---_1RD1LC_0RE0RC_1LF0LD_1LG0LF_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1LD1RC_0LE0LC_1RF0RD_1RG0RF_1LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1969_19 : ~halts (TM_from_str "1RB1RG_0RC---_1RD1LE_0LE1LC_1LG0LF_1LD0LF_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1LD1RE_0RE1RC_1RG0RF_1RD0RF_0LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1969_20 : ~halts (TM_from_str "1RB1RG_0RC---_1RD1LE_0LE1LC_1LG0LF_1LD1RD_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1LD1RE_0RE1RC_1RG0RF_1RD1LD_0LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1969_21 : ~halts (TM_from_str "1RB1RG_0RC---_1RD1LE_0RE1RA_1LF1RE_0LE0LA_0LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1LD1RE_0LE1LA_1RF1LE_0RE0RA_0RF0LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1969_22 : ~halts (TM_from_str "1RB1RG_0RC---_1RD1LE_0RE1RA_1LF1RE_1LA0LA_0LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1LD1RE_0LE1LA_1RF1LE_1RA0RA_0RF0LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1969_23 : ~halts (TM_from_str "1RB1RG_0RC---_1RD1LE_0RE1RA_1LF1RE_1LF0LA_0LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1LD1RE_0LE1LA_1RF1LE_1RF0RA_0RF0LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1969_24 : ~halts (TM_from_str "1RB1RG_0RC---_1RD1RC_1LE1RF_1LB1LD_1RD0RA_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1LD1LC_1RE1LF_1RB1RD_1LD0LA_0RE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
