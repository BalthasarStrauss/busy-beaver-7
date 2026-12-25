(* CTL7D_232.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 232) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_00 : ~halts (TM_from_str "1RB0LA_1RC---_0RD0RG_1RE0LG_0LF1RA_0LC1LF_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0LD0LG_1LE0RG_0RF1LA_0RC1RF_0RE0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_01 : ~halts (TM_from_str "1RB0LA_1RC---_0RD1LE_1RE0LG_1LC1RF_1RA0LF_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0LD1RE_1LE0RG_1RC1LF_1LA0RF_0RD0LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_02 : ~halts (TM_from_str "1RB0LA_1RC---_0RD1RA_1LE0RE_0LF1LF_1RA0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0LD1LA_1RE0LE_0RF1RF_1LA0RG_1RF0RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_03 : ~halts (TM_from_str "1RB0LA_1RC---_0RD1RA_1LE1RA_0LE0LF_1LG0LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0LD1LA_1RE1LA_0RE0RF_1RG0RG_1LA0RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_04 : ~halts (TM_from_str "1RB0LA_1RC---_0RD1RA_1LE1RA_1RE1LF_1LG0LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0LD1LA_1RE1LA_1LE1RF_1RG0RG_1LA0RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_05 : ~halts (TM_from_str "1RB0LA_1RC---_0RD1RC_1RE1RA_0LF0LE_0LG1LF_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0LD1LC_1LE1LA_0RF0RE_0RG1RF_0LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_06 : ~halts (TM_from_str "1RB0LA_1RC---_0RD1RD_1LE1RA_0LF0RG_1LC0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0LD1LD_1RE1LA_0RF0LG_1RC0RG_1RF0RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_07 : ~halts (TM_from_str "1RB0LA_1RC---_0RD1RD_1LE1RA_0LF0RG_1RA0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0LD1LD_1RE1LA_0RF0LG_1LA0RG_1RF0RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_08 : ~halts (TM_from_str "1RB0LA_1RC---_0RD1RG_1RE0LF_0LF1RA_0LC1LF_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0LD1LG_1LE0RF_0RF1LA_0RC1RF_0RD0LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_232_09 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0RA_0LF0LE_1RG0LF_0LE0RC_1RG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1RD0LA_0RF0RE_1LG0RF_0RE0LC_1LG1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_10 : ~halts (TM_from_str "1RB0LA_1RC---_1LD1LE_1RF0LC_0RD0LG_0RA1RE_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1RD1RE_1LF0RC_0LD0RG_0LA1LE_0LC0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_11 : ~halts (TM_from_str "1RB0LA_1RC---_1LD1RA_0LD1RE_0LF0RC_1RA0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1RD1LA_0RD1LE_0RF0LC_1LA0RG_1RF0RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_12 : ~halts (TM_from_str "1RB0LA_1RC---_1LD1RA_0LF1RE_---0RC_1RA0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1RD1LA_0RF1LE_---0LC_1LA0RG_1RF0RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_13 : ~halts (TM_from_str "1RB0LA_1RC---_1LD1RA_0LF1RE_0LD0RC_1RA0LG_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1RD1LA_0RF1LE_0RD0LC_1LA0RG_1RF0LE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_14 : ~halts (TM_from_str "1RB0LA_1RC---_1LD1RA_0LF1RE_0RC0LD_1RA0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1RD1LA_0RF1LE_0LC0RD_1LA0RG_1RF0RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_15 : ~halts (TM_from_str "1RB0LA_1RC---_1LD1RG_0RF1LE_1RA0LC_0RA1RF_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1RD1LG_0LF1RE_1LA0RC_0LA1LF_1RD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_16 : ~halts (TM_from_str "1RB0LA_1RC---_1RD0LE_0RE0LC_0LF0RA_0LG1LE_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1LD0RE_0LE0RC_0RF0LA_0RG1RE_1LA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_17 : ~halts (TM_from_str "1RB0LA_1RC---_1RD0RA_1LE0RG_0LF1LE_0LG0LF_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1LD0LA_1RE0LG_0RF1RE_0RG0RF_1RC1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_18 : ~halts (TM_from_str "1RB0LA_1RC---_1RD0RA_1RE0LD_1LF0RC_0LD1LG_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1LD0LA_1LE0RD_1RF0LC_0RD1RG_1RD1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_19 : ~halts (TM_from_str "1RB0LA_1RC---_1RD0RD_0LE0RF_1RA1LE_1RG1LC_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1LD0LD_0RE0LF_1LA1RE_1LG1RC_1LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_20 : ~halts (TM_from_str "1RB0LA_1RC---_1RD0RG_1LE0LG_1LF0LF_1RA0LE_0LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1LD0LG_1RE0RG_1RF0RF_1LA0RE_0RF0LF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_21 : ~halts (TM_from_str "1RB0LA_1RC---_1RD0RG_1LE1LC_1LF0LF_1RA0LE_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1LD0LG_1RE1RC_1RF0RF_1LA0RE_0RF1LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_22 : ~halts (TM_from_str "1RB0LA_1RC---_1RD1RA_1LE0LG_0RD0LF_1RA0LE_1LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1LD1LA_1RE0RG_0LD0RF_1LA0RE_1RF0LF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_23 : ~halts (TM_from_str "1RB0LA_1RC---_1RD1RA_1LE0LG_1LF0LF_1RA0LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1LD1LA_1RE0RG_1RF0RF_1LA0RE_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_232_24 : ~halts (TM_from_str "1RB0LA_1RC---_1RD1RA_1LE0LG_1LF0LF_1RA0LE_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1LD1LA_1RE0RG_1RF0RF_1LA0RE_1LA0LG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
