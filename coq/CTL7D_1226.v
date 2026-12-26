(* CTL7D_1226.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1226) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1226_00 : ~halts (TM_from_str "1RB1LD_1LC1RG_0RF0LD_1LE1LB_0RF1RC_1RA1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_0LF0RD_1RE1RB_0LF1LC_1LA1LE_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1226_01 : ~halts (TM_from_str "1RB1LD_1RC---_1RD0RD_0RE0LG_1LE0RF_0LA1RA_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1LD0LD_0LE0RG_1RE0LF_0RA1LA_1RF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1226_02 : ~halts (TM_from_str "1RB1LD_1RC0LB_1LA0RF_0LA1LE_1LB1LG_0RD1RC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RB_1RA0LF_0RA1RE_1RB1RG_0LD1LC_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1226_03 : ~halts (TM_from_str "1RB1LD_1RC0LF_1RD0RG_1RE1RB_1LB1LD_1LA1LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1LD0LG_1LE1LB_1RB1RD_1RA1RB_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1226_04 : ~halts (TM_from_str "1RB1LD_1RC0LG_1LD0RF_1RE0LE_1RA1LB_0RD---_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_1RD0LF_1LE0RE_1LA1RB_0LD---_1RB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1226_05 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LA0RG_0LA1LE_0RF1LA_---0LA_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1RA0LG_0RA1RE_0LF1RA_---0RA_0LF1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1226_06 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LA1RC_0LG1LE_0LA0LF_---1LD_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1RA1LC_0RG1RE_0RA0RF_---1RD_0LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1226_07 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LD1RA_0LB0LE_1RA0LF_0LG0LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1RD1LA_0RB0RE_1LA0RF_0RG0RD_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1226_08 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RD_---0LE_1LC1LA_1LG1RF_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0LD_---0RE_1RC1RA_1RG1LF_1RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1226_09 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD1LA_1LE0RB_1RF0LD_---0RA_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1LD1RA_1RE0LB_1LF0RD_---0LA_1LF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1226_10 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LF0LE_1LB0LG_---1RG_0RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RF0RE_1RB0RG_---1LG_0LE1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1226_11 : ~halts (TM_from_str "1RB1LD_1RC1LF_1RD0RA_1LA1LE_0LD0RF_0RG1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RF_1LD0LA_1RA1RE_0RD0LF_0LG1LE_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1226_12 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RE_0LF1LE_1RB0LA_1LB1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LE_0RF1RE_1LB0RA_1RB1RG_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1226_13 : ~halts (TM_from_str "1RB1LE_0LC---_1LD1LC_1RE1RA_0RF0LA_1RG0LD_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC---_1RD1RC_1LE1LA_0LF0RA_1LG0RD_0LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1226_14 : ~halts (TM_from_str "1RB1LE_0LC---_1LF1RD_1LA1RF_1LF0LA_0RC1LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC---_1RF1LD_1RA1LF_1RF0RA_0LC1RG_1LA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1226_15 : ~halts (TM_from_str "1RB1LE_0LC---_1RG1RD_1LA1RF_1LF0LA_0RC1LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC---_1LG1LD_1RA1LF_1RF0RA_0LC1RG_1LA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1226_16 : ~halts (TM_from_str "1RB1LE_0LC0LB_1LD1LC_1RE1LG_1RA0RF_1LD1RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RB_1RD1RC_1LE1RG_1LA0LF_1RD1LE_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1226_17 : ~halts (TM_from_str "1RB1LE_0LC0RF_1RD0RC_0LA0RG_1LF0LC_1RB0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LF_1LD0LC_0RA0LG_1RF0RC_1LB0RE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1226_18 : ~halts (TM_from_str "1RB1LE_0LC1LC_1RD1LB_0RA0LD_1RF0RG_1RC1RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1RC_1LD1RB_0LA0RD_1LF0LG_1LC1LE_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1226_19 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RA_0LA0RA_1LF0LC_0RE0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LA_0RA0LA_1RF0RC_0LE0RG_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1226_20 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1RA_1LA---_1LF0LA_1LB1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD1LA_1RA---_1RF0RA_1RB1RG_1RA1RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1226_21 : ~halts (TM_from_str "1RB1LE_0RC0RA_0LD1RG_1LA1RE_0LF---_1LC0LD_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_0RD1LG_1RA1LE_0RF---_1RC0RD_0LB1RB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1226_22 : ~halts (TM_from_str "1RB1LE_0RC0RE_1RD0LG_0LE0LA_0LA0LF_1LC---_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LE_1LD0RG_0RE0RA_0RA0RF_1RC---_0LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1226_23 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0LA_1LE1RE_1LA1LC_0RG1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0RA_1RE1LE_1RA1RC_0LG1LB_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1226_24 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1LA_1RD1LC_0LC0LG_1LC1RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1RA_1LD1RC_0RC0RG_1RC1LE_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
