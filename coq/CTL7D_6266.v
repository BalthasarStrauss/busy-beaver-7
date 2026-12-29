(* CTL7D_6266.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6266) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6266_00 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LA0RB_0LG1RE_0LF0RB_---0LC_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LD_1RA0LB_0RG1LE_0RF0LB_---0RC_0LA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6266_01 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RE_0LG1RE_1RF0RE_1LG0RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RA0LE_0RG1LE_1LF0LE_1RG0LE_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6266_02 : ~halts (TM_from_str "1RB0LE_0LC0RA_1LC1RD_0RB1LA_1LF---_0RD1LG_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LA_1RC1LD_0LB1RA_1RF---_0LD1RG_0RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6266_03 : ~halts (TM_from_str "1RB0LE_0RC0LD_0RD0LA_0RE1LG_1LF0LB_1LA---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RD_0LD0RA_0LE1RG_1RF0RB_1RA---_0RA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6266_04 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD0RG_0LA1LB_1RF0LD_1LD1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RF_1LD0LG_0RA1RB_1LF0RD_1RD1LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6266_05 : ~halts (TM_from_str "1RB0LE_0RC0RB_1RD1LG_1LA0RF_0LE1RC_0RC1RC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_1LD1RG_1RA0LF_0RE1LC_0LC1LC_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6266_06 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA0RB_1LE1RG_---1LF_0RB0LB_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1RA0LB_1RE1LG_---1RF_0LB0RB_1LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6266_07 : ~halts (TM_from_str "1RB0LE_1RC1LG_1RD0RE_1LC0RC_1LB1LF_0LG---_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RG_1LD0LE_1RC0LC_1RB1RF_0RG---_1RA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6266_08 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD1RC_1LE0LG_1LF---_1LG1LB_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD1LC_1RE0RG_1RF---_1RG1RB_0LC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6266_09 : ~halts (TM_from_str "1RB0LF_0RC1LA_0RD0RB_1LE---_0LE1RA_1RA1LG_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RA_0LD0LB_1RE---_0RE1LA_1LA1RG_0RF0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6266_10 : ~halts (TM_from_str "1RB0LF_0RC1LA_0RD0RB_1LE---_0LE1RA_1RE1LG_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RA_0LD0LB_1RE---_0RE1LA_1LE1RG_1LB0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6266_11 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD1LA_0LC0LE_0RF0RA_1RA1LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1RD1RA_0RC0RE_0LF0LA_1LA1RG_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6266_12 : ~halts (TM_from_str "1RB0LF_1LC1LB_0RD0LC_1RE0RG_1RA0LA_0RD1RD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RB_0LD0RC_1LE0LG_1LA0RA_0LD1LD_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6266_13 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0RB_0RB0LE_1LA1LB_0LD1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD0LB_0LB0RE_1RA1RB_0RD1RG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6266_14 : ~halts (TM_from_str "1RB0LG_0LC0RA_1LE1RD_0RB---_0RB0LF_1LA0LG_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_1RE1LD_0LB---_0LB0RF_1RA0RG_0RE1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6266_15 : ~halts (TM_from_str "1RB0LG_0RC1LG_1LD1RD_1LE0RA_0RB1LF_0LA---_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RG_1RD1LD_1RE0LA_0LB1RF_0RA---_0RE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6266_16 : ~halts (TM_from_str "1RB0LG_1LB1RC_1LE0RD_0RC0LB_0LF1LG_1LF1RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB1LC_1RE0LD_0LC0RB_0RF1RG_1RF1LB_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6266_17 : ~halts (TM_from_str "1RB0LG_1RC0RB_1RD0LA_1LE0RE_1LA0LF_---1LG_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_1LD0RA_1RE0LE_1RA0RF_---1RG_1LE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6266_18 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD0LE_1LE0LD_1LA1LF_1LG0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD0RE_1RE0RD_1RA1RF_1RG0RC_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6266_19 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RG0LD_1RA0LF_1LF1RE_0LG1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_1LG0RD_1LA0RF_1RF1LE_0RG1RC_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6266_20 : ~halts (TM_from_str "1RB0RA_1LC1LG_1LA0LD_1LE1RC_1LF---_0RB0LE_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RG_1RA0RD_1RE1LC_1RF---_0LB0RE_0RC1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6266_21 : ~halts (TM_from_str "1RB0RB_1LB1RC_1LF0RD_1LE0RC_0LF0RD_1LG1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RB1LC_1RF0LD_1RE0LC_0RF0LD_1RG1LA_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6266_22 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RE0LD_0LB0RC_0RA0RF_0LC1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LE0RD_0RB0LC_0LA0LF_0RC1LG_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6266_23 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD1RA_1LE0LD_0RB1LA_0LA0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LF_1RD1LA_1RE0RD_0LB1RA_0RA0LG_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6266_24 : ~halts (TM_from_str "1RB0RC_0RC1RB_0LD1RD_0RE1LE_1LF0LG_1LG---_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LB_0RD1LD_0LE1RE_1RF0RG_1RG---_1RA1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
