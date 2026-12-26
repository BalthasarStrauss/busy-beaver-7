(* CTL7D_1426.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1426) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1426_00 : ~halts (TM_from_str "1RB1RC_0LA1RE_1LD---_1RE1RD_1LF0RA_1RB0LG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1LE_1RD---_1LE1LD_1RF0LA_1LB0RG_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1426_01 : ~halts (TM_from_str "1RB1RC_0LA1RE_1RD---_1RE0LG_1RF0RD_1LG0RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1LE_1LD---_1LE0RG_1LF0LD_1RG0LA_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1426_02 : ~halts (TM_from_str "1RB1RC_0LA1RE_1RD---_1RE1RD_1LF0RA_1RG0LG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1LE_1LD---_1LE1LD_1RF0LA_1LG0RG_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1426_03 : ~halts (TM_from_str "1RB1RC_0LA1RF_1LA1RD_1LE1LG_0LC0LE_1RG---_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1LF_1RA1LD_1RE1RG_0RC0RE_1LG---_0RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1426_04 : ~halts (TM_from_str "1RB1RC_0LA1RF_1LD0LE_1RA1LC_1LC0RD_0LD1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1LF_1RD0RE_1LA1RC_1RC0LD_0RD1LG_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1426_05 : ~halts (TM_from_str "1RB1RC_0LA1RF_1RD1LD_1LA0LE_0LB1LD_0RB1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1LF_1LD1RD_1RA0RE_0RB1RD_0LB1LG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1426_06 : ~halts (TM_from_str "1RB1RC_0LA1RF_1RD1LD_1LA0LE_0LB1LD_0RB1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1LF_1LD1RD_1RA0RE_0RB1RD_0LB1LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1426_07 : ~halts (TM_from_str "1RB1RC_0LA1RG_1RD0RD_1LE0LF_0LE0LD_1LA0RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1LG_1LD0LD_1RE0RF_0RE0RD_1RA0LF_0LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1426_08 : ~halts (TM_from_str "1RB1RC_0LA1RG_1RD1LD_1LA0LE_0LB1RF_0LC---_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1LG_1LD1RD_1RA0RE_0RB1LF_0RC---_0LB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1426_09 : ~halts (TM_from_str "1RB1RC_0LB0LC_1RD---_0RE0LG_0RF0RG_1LF0LA_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RB0RC_1LD---_0LE0RG_0LF0LG_1RF0RA_0RE0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1426_10 : ~halts (TM_from_str "1RB1RC_0LB0RC_1LD0RA_0RA1LE_1LF0LA_1LA0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RB0LC_1RD0LA_0LA1RE_1RF0RA_1RA0RG_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1426_11 : ~halts (TM_from_str "1RB1RC_0LB0RC_1LD0RF_1RA0LE_0RC0LD_1RA0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RB0LC_1RD0LF_1LA0RE_0LC0RD_1LA0LG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1426_12 : ~halts (TM_from_str "1RB1RC_0LB0RC_1LD0RF_1RA0LE_1RB0LD_1RA0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RB0LC_1RD0LF_1LA0RE_1LB0RD_1LA0LG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1426_13 : ~halts (TM_from_str "1RB1RC_0LB1RC_1LD1RF_---1LE_1LF0LA_1RA1LG_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RB1LC_1RD1LF_---1RE_1RF0RA_1LA1RG_0RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1426_14 : ~halts (TM_from_str "1RB1RC_0LC---_0LD1RD_1LE1RG_0LF0LE_1RF1LD_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_0RD1LD_1RE1LG_0RF0RE_1LF1RD_0LD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1426_15 : ~halts (TM_from_str "1RB1RC_0LC---_0LG0RD_1LE0LG_1LF0LF_1RA0LE_0RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_0RG0LD_1RE0RG_1RF0RF_1LA0RE_0LF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1426_16 : ~halts (TM_from_str "1RB1RC_0LC---_0LG0RD_1LE0LG_1LF0LF_1RA0LE_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_0RG0LD_1RE0RG_1RF0RF_1LA0RE_1LC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1426_17 : ~halts (TM_from_str "1RB1RC_0LC---_0LG0RD_1LE1RA_1LF0LF_1RA0LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_0RG0LD_1RE1LA_1RF0RF_1LA0RE_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1426_18 : ~halts (TM_from_str "1RB1RC_0LC---_0LG0RD_1LE1RA_1LF0LF_1RA0LE_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_0RG0LD_1RE1LA_1RF0RF_1LA0RE_1RC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1426_19 : ~halts (TM_from_str "1RB1RC_0LC---_0RA1RD_1LE0LA_1RC1LF_0LE0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_0LA1LD_1RE0RA_1LC1RF_0RE0RG_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1426_20 : ~halts (TM_from_str "1RB1RC_0LC---_0RD1RD_1LE1RG_0LF0LE_1RG1LD_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_0LD1LD_1RE1LG_0RF0RE_1LG1RD_1LF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1426_21 : ~halts (TM_from_str "1RB1RC_0LC---_0RE1LD_1RC0LD_1LC1RF_1RG1RE_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_0LE1RD_1LC0RD_1RC1LF_1LG1LE_1LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1426_22 : ~halts (TM_from_str "1RB1RC_0LC---_1LC0RD_1LE0LG_1LF0LF_1RA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RC0LD_1RE0RG_1RF0RF_1LA0RE_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1426_23 : ~halts (TM_from_str "1RB1RC_0LC---_1LC0RD_1LE1RA_1LF0LF_1RG0LE_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RC0LD_1RE1LA_1RF0RF_1LG0RE_0RD1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1426_24 : ~halts (TM_from_str "1RB1RC_0LC---_1LC0RD_1LE1RA_1LF0LG_1RA0LE_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RC0LD_1RE1LA_1RF0RG_1LA0RE_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
