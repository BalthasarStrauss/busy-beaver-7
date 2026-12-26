(* CTL7D_1532.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1532) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1532_00 : ~halts (TM_from_str "1RB1LB_1RC0RF_1LD0RB_1LE0LC_0RA0LD_1RE0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LF_1RD0LB_1RE0RC_0LA0RD_1LE0LG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1532_01 : ~halts (TM_from_str "1RB1LB_1RC1RD_0LD0RA_1LE1LD_0RA1LF_---0LG_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LD_0RD0LA_1RE1RD_0LA1RF_---0RG_1LE0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1532_02 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LA_1RE0LC_1RG1RF_0RD1RF_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RA_1LE0RC_1LG1LF_0LD1LF_0LA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1532_03 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LG_1LG1RE_0RF0RB_0RG0RC_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1LD0RG_1RG1LE_0LF0LB_0LG0LC_0RC0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1532_04 : ~halts (TM_from_str "1RB1LC_0LA0LD_1LA0LA_0RE1RD_1RG1RF_0RB1LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RD_1RA0RA_0LE1LD_1LG1LF_0LB1RD_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1532_05 : ~halts (TM_from_str "1RB1LC_0LA0LG_1LD1LB_1RE0LD_1RE0RF_1LA1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RG_1RD1RB_1LE0RD_1LE0LF_1RA1LF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1532_06 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LD1LA_1RE1RF_0RB1RD_0LC0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LD_1RD1RA_1LE1LF_0LB1LD_0RC0RG_---1RF") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1532_07 : ~halts (TM_from_str "1RB1LC_0LA0RE_1LD0LC_0LE1LD_1RF0LE_1RB1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LE_1RD0RC_0RE1RD_1LF0RE_1LB1LG_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1532_08 : ~halts (TM_from_str "1RB1LC_0LA1LC_0LD1LC_1RE0LE_0RF1LG_1LA1RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RC_0RD1RC_1LE0RE_0LF1RG_1RA1LE_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1532_09 : ~halts (TM_from_str "1RB1LC_0LA1LD_1LA1LG_---1LE_0RF0LB_0RA1RF_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RD_1RA1RG_---1RE_0LF0RB_0LA1LF_1RE0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1532_10 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RF1RE_0RB1RG_---1RB_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LF1LE_0LB1LG_---1LB_1LB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1532_11 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RF1RE_0RB1RG_---1RC_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LF1LE_0LB1LG_---1LC_0LB1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1532_12 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RF1RE_1RB1RE_---1RG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LF1LE_1LB1LE_---1LG_0LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1532_13 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LF_0RG1LE_0RB1RE_1RB0RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RF_0LG1RE_0LB1LE_1LB0LB_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1532_14 : ~halts (TM_from_str "1RB1LC_0LA1RF_1LD0RE_0RC1LG_1RC0LF_1LE0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LF_1RD0LE_0LC1RG_1LC0RF_1RE0LB_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1532_15 : ~halts (TM_from_str "1RB1LC_0LC---_1LF1LD_1LE0LA_0RF1LB_1RA1RG_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC---_1RF1RD_1RE0RA_0LF1RB_1LA1LG_1LF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1532_16 : ~halts (TM_from_str "1RB1LC_0LC0LB_1LE0LD_1LA0RF_0LF0LB_0RG1RD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0RB_1RE0RD_1RA0LF_0RF0RB_0LG1LD_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1532_17 : ~halts (TM_from_str "1RB1LC_0LC0LD_0RB1LA_1RF1LE_1RC1LG_0RA1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0RD_0LB1RA_1LF1RE_1LC1RG_0LA1LG_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1532_18 : ~halts (TM_from_str "1RB1LC_0LC0RD_0LA1LA_1RE1LC_0LD1RF_0RG0RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_0RA1RA_1LE1RC_0RD1LF_0LG0LE_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1532_19 : ~halts (TM_from_str "1RB1LC_0RC0LB_1LC0LD_0LE1LG_1RE0RF_1LB1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RB_1RC0RD_0RE1RG_1LE0LF_1RB1LF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1532_20 : ~halts (TM_from_str "1RB1LC_0RC0RA_0LD0RA_1LA1LE_0LF---_0RG0LG_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LA_0RD0LA_1RA1RE_0RF---_0LG0RG_1RB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1532_21 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LB1RD_0RE0LB_1RC0LA_1LA0LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RF_1RB1LD_0LE0RB_1LC0RA_1RA0RG_0LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1532_22 : ~halts (TM_from_str "1RB1LC_0RC1LF_1RD0LA_0RE1RF_1LA1RA_0RG1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RF_1LD0RA_0LE1LF_1RA1LA_0LG1RA_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1532_23 : ~halts (TM_from_str "1RB1LC_0RC1RD_1LA0LA_1LA1RE_0RF1RG_---1RG_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LD_1RA0RA_1RA1LE_0LF1LG_---1LG_1RA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1532_24 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0RD_0RE1LG_1LD1RF_1LA1RD_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD0LD_0LE1RG_1RD1LF_1RA1LD_0RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
