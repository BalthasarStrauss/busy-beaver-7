(* CTL7D_1231.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1231) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1231_00 : ~halts (TM_from_str "1RB1LF_1LC0RE_---0LD_0RE0LD_1LA1RE_1LC1LG_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_---0RD_0LE0RD_1RA1LE_1RC1RG_0RA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1231_01 : ~halts (TM_from_str "1RB1LF_1LC0RE_---0LD_0RE1RF_1LA1RE_0LC1LG_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_---0RD_0LE1LF_1RA1LE_0RC1RG_0RA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1231_02 : ~halts (TM_from_str "1RB1LF_1LC0RE_---0LD_1LA0LD_1LA1RE_1LB1LG_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_---0RD_1RA0RD_1RA1LE_1RB1RG_0RA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1231_03 : ~halts (TM_from_str "1RB1LF_1LC0RE_---0LD_1LA0LD_1LA1RE_1LB1LG_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_---0RD_1RA0RD_1RA1LE_1RB1RG_0RA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1231_04 : ~halts (TM_from_str "1RB1LF_1LC0RE_---0LD_1LA0LD_1LA1RE_1LB1LG_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_---0RD_1RA0RD_1RA1LE_1RB1RG_1LF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1231_05 : ~halts (TM_from_str "1RB1LF_1LC0RE_---0LD_1LA1LG_1RA0LG_1RA1RB_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_---0RD_1RA1RG_1LA0RG_1LA1LB_1RE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1231_06 : ~halts (TM_from_str "1RB1LF_1LC0RE_---0LD_1LA1LG_1RF0LG_1RB0RE_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_---0RD_1RA1RG_1LF0RG_1LB0LE_1RE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1231_07 : ~halts (TM_from_str "1RB1LF_1LC0RE_---0LD_1LA1RF_1LA1RE_0LC1LG_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_---0RD_1RA1LF_1RA1LE_0RC1RG_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1231_08 : ~halts (TM_from_str "1RB1LF_1LC0RE_---1LD_1LA1RB_1RG1RD_0RC0LE_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_---1RD_1RA1LB_1LG1LD_0LC0RE_0RA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1231_09 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LA0LD_1RE0RF_0RB0RD_0LG1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0RA0RD_1LE0LF_0LB0LD_0RG1RA_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1231_10 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LA0LD_1RE1LG_1RF0LD_1LC0RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0RA0RD_1LE1RG_1LF0RD_1RC0LB_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1231_11 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LA1LD_1RE0LG_0LA1RA_---1RE_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0RA1RD_1LE0RG_0RA1LA_---1LE_0RC1RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1231_12 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LC1LD_1LA0LE_0RB1RB_1LG---_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0RC1RD_1RA0RE_0LB1LB_1RG---_0RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1231_13 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LC1LD_1LA1LC_0RB1RB_1LG---_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0RC1RD_1RA1RC_0LB1LB_1RG---_0RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1231_14 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LD0LC_0LE0LA_1LA1RE_1LG1LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0RD0RC_0RE0RA_1RA1LE_1RG1RD_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1231_15 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LD0LC_0LE1LB_1LA1RE_0LG0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0RD0RC_0RE1RB_1RA1LE_0RG0RA_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1231_16 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LD0LC_0LE1LB_1LA1RE_1LG0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0RD0RC_0RE1RB_1RA1LE_1RG0RA_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1231_17 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LD0LC_1LA0LE_0RA0LE_1LG---_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0RD0RC_1RA0RE_0LA0RE_1RG---_0RE1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1231_18 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LD0LC_1LA1RG_0RA0LE_1LG---_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0RD0RC_1RA1LG_0LA0RE_1RG---_0RE1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1231_19 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LD1LD_1RE0LA_0RA1RD_1LG1LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0RD1RD_1LE0RA_0LA1LD_1RG1RA_---0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1231_20 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LE1LD_0LC1LE_1RA1RB_---1LG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0RE1RD_0RC1RE_1LA1LB_---1RG_1LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1231_21 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LG0LD_1LA1LE_0RF---_0RG0LD_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0RG0RD_1RA1RE_0LF---_0LG0RD_1RC0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1231_22 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RA0LD_1LA1LB_1RB0RA_0LC1LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0LA0RD_1RA1RB_1LB0LA_0RC1RG_1RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1231_23 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RB1LD_1LE1LB_1RA0LG_1LC1LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0LB1RD_1RE1RB_1LA0RG_1RC1RC_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1231_24 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RD0LC_1LA---_1LA1RE_0LA1LG_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0LD0RC_1RA---_1RA1LE_0RA1RG_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
