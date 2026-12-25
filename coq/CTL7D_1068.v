(* CTL7D_1068.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1068) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1068_00 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0LG_1LE1RF_1LF1LF_1RC1RA_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_0LD0RG_1RE1LF_1RF1RF_1LC1LA_1RC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1068_01 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0LG_1LE1RF_1RA1LF_1RC1RA_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_0LD0RG_1RE1LF_1LA1RF_1LC1LA_1RC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1068_02 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0LG_1LE1RF_1RE1LF_1RC1RA_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_0LD0RG_1RE1LF_1LE1RF_1LC1LA_1RC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1068_03 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RG_1LE1RC_1LF0RA_0LG0LE_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_0LD0LG_1RE1LC_1RF0LA_0RG0RE_0RA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1068_04 : ~halts (TM_from_str "1RB1LE_0RC---_0RD1LE_1RE1RA_1RF0RA_1LG0LF_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_0LD1RE_1LE1LA_1LF0LA_1RG0RF_0RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1068_05 : ~halts (TM_from_str "1RB1LE_0RC---_0RD1RC_1RE1LF_0LA0RA_1RG1LD_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_0LD1LC_1LE1RF_0RA0LA_1LG1RD_0RF0RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1068_06 : ~halts (TM_from_str "1RB1LE_0RC---_1LB1RD_1LA0RF_1RD1LG_0LA1LF_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RB1LD_1RA0LF_1LD1RG_0RA1RF_1LC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1068_07 : ~halts (TM_from_str "1RB1LE_0RC---_1LC1LD_0RE0LF_1RG0LA_1RE1LF_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RC1RD_0LE0RF_1LG0RA_1LE1RF_0LA0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1068_08 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0LG_0RE0LA_1RF1RD_1RG0RB_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD0RG_0LE0RA_1LF1LD_1LG0LB_1RC0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1068_09 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RE_0LA0RD_1RD0LF_0LG0LA_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LE_0RA0LD_1LD0RF_0RG0RA_0LC1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1068_10 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RE_0LA1RF_1RD0LC_0RC1LG_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LE_0RA1LF_1LD0RC_0LC1RG_0RB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1068_11 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RG_1LE0LB_0LA1LF_0LD0RG_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LG_1RE0RB_0RA1RF_0RD0LG_0LA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1068_12 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA0LG_0RC0LD_1LD0RE_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_0RA0RG_0LC0RD_1RD0LE_1RC0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1068_13 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0RA0LA_0LA0LF_0RG1LG_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_0LA0RA_0RA0RF_0LG1RG_1LD0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1068_14 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RF_1LE0LE_1RF0LD_0RC0RG_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LF_1RE0RE_1LF0RD_0LC0LG_0LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1068_15 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0LA_1RE1RG_1RF0LC_1LC0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0RA_1LE1LG_1LF0RC_1RC0LE_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1068_16 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0LB_0RE1RB_1LF0RG_0LA1RE_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0RB_0LE1LB_1RF0LG_0RA1LE_0LF0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1068_17 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0LG_1RE0LG_1LF1RC_1RG1LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0RG_1LE0RG_1RF1LC_1LG1RG_1LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1068_18 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RF_0LA1RF_0LD1LF_1RA0RG_0LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LF_0RA1LF_0RD1RF_1LA0LG_0RB1RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1068_19 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RF_0RE0RB_1LF1LG_0LA1LF_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LF_0LE0LB_1RF1RG_0RA1RF_0RE0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1068_20 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RF_1LA0LE_0LA0RD_0LA1RG_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LF_1RA0RE_0RA0LD_0RA1LG_0RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1068_21 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RF_1LA0LE_0LA1LE_0LF0RG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LF_1RA0RE_0RA1RE_0RF0LG_1LA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1068_22 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RF_1LA0RE_0LA0RG_0LA0LE_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LF_1RA0LE_0RA0LG_0RA0RE_1LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1068_23 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RF_1LA0RE_0LA0RG_0LA0LE_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LF_1RA0LE_0RA0LG_0RA0RE_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1068_24 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RF_1LA0RE_0LA0RG_0LA0LF_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LF_1RA0LE_0RA0LG_0RA0RF_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
