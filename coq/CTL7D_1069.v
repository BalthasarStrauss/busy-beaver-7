(* CTL7D_1069.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1069) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1069_00 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RF_1LA0RE_0LA0RG_0LG0LE_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LF_1RA0LE_0RA0LG_0RG0RE_1LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1069_01 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RF_1LA0RE_0LA0RG_0LG0LF_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LF_1RA0LE_0RA0LG_0RG0RF_1LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1069_02 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RF_1LA0RE_0LA1RG_0LA0LE_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LF_1RA0LE_0RA1LG_0RA0RE_1LA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1069_03 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RF_1LA0RG_0LA0RF_0LA0LE_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LF_1RA0LG_0RA0LF_0RA0RE_1LD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1069_04 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RF_1LA0RG_0LA0RF_0LA0LF_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LF_1RA0LG_0RA0LF_0RA0RF_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1069_05 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RF_1LA0RG_0LA0RF_0LA0LF_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LF_1RA0LG_0RA0LF_0RA0RF_1LD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1069_06 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RF_1LA1LC_0LA0RG_0LA1RE_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LF_1RA1RC_0RA0LG_0RA1LE_1LA0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1069_07 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RF_1LE0LA_0LA1LE_0LF0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LF_1RE0RA_0RA1RE_0RF0LG_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1069_08 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RF_1LE0LA_0LA1LE_0LF0RG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LF_1RE0RA_0RA1RE_0RF0LG_1LA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1069_09 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RF_1LE0LE_0LA1LE_0LF0RG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LF_1RE0RE_0RA1RE_0RF0LG_1LA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1069_10 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RF_1RE0LA_0LA1LD_0LF0RG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LF_1LE0RA_0RA1RD_0RF0LG_1LA1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1069_11 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RF_1RE0LA_0LA1LE_0LF0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LF_1LE0RA_0RA1RE_0RF0LG_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1069_12 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RF_1RE0LA_0LA1LE_0LF0RG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LF_1LE0RA_0RA1RE_0RF0LG_1LA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1069_13 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RF_1RE0LE_0LA1LE_0LF0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LF_1LE0RE_0RA1RE_0RF0LG_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1069_14 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RF_1RE0LE_0LA1LE_0LF0RG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LF_1LE0RE_0RA1RE_0RF0LG_1LA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1069_15 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RF_1RE1LF_0LA1LE_0LF0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LF_1LE1RF_0RA1RE_0RF0LG_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1069_16 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1LC_1LA0RC_1LF0LG_---0LG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD1RC_1RA0LC_1RF0RG_---0RG_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1069_17 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RC_1LA0RG_0LF0LE_0RG0LA_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LC_1RA0LG_0RF0RE_0LG0RA_1LG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1069_18 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RE_1LA0LE_0RF1LF_0LA0LG_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LE_1RA0RE_0LF1RF_0RA0RG_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1069_19 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RF_0LE1RG_1LC1LE_0LF0LC_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LF_0RE1LG_1RC1RE_0RF0RC_0LB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1069_20 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RF_1LA0LC_0LA0RG_0RE1RA_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LF_1RA0RC_0RA0LG_0LE1LA_0RA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1069_21 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RF_1LA0LC_0LA0RG_0RE1RA_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LF_1RA0RC_0RA0LG_0LE1LA_0RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1069_22 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RF_1LA0LC_0LA0RG_0RE1RB_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LF_1RA0RC_0RA0LG_0LE1LB_0RF0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1069_23 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RF_1LA0RE_0LA0RG_0RE1RB_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LF_1RA0LE_0RA0LG_0LE1LB_0RA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1069_24 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RF_1LA0RE_0LA0RG_0RE1RB_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LF_1RA0LE_0RA0LG_0LE1LB_0RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
